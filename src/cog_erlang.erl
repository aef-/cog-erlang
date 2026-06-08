-module(cog_erlang).
-export([main/1]).

main(["--output", OutputFile | Files]) when Files =/= [] ->
    Documents = lists:filtermap(fun index_file/1, Files),
    ok = file:write_file(OutputFile, encode_index(Documents)),
    halt(0);
main(_) ->
    io:format(standard_error, "usage: cog-erlang --output <output> <files...>~n", []),
    halt(1).

%%====================================================================
%% File indexing
%%====================================================================

index_file(Path) ->
    Dir = filename:dirname(Path),
    %% Common Erlang project include search paths relative to project root
    Includes = lists:usort([Dir, "include", filename:join(Dir, "../include")]),
    %% {location, {1,1}} enables column tracking in annotations
    case epp:parse_file(Path, [{includes, Includes}, {location, {1,1}}]) of
        {ok, Forms} ->
            ValidForms = [F || F <- Forms, element(1, F) =/= error],
            Doc = build_document(Path, ValidForms),
            progress("file_done", Path),
            {true, Doc};
        {error, Reason} ->
            progress("file_error", Path),
            io:format(standard_error, "warning: ~s: ~p~n", [Path, Reason]),
            false
    end.

build_document(Path, Forms) ->
    Module = find_module(Forms, Path),
    {Occs, Syms} = process_forms(Module, Forms),
    #{path => Path, lang => "Erlang", occs => Occs, syms => Syms}.

find_module(Forms, Path) ->
    case [M || {attribute, _, module, M} <- Forms, is_atom(M)] of
        [M | _] -> atom_to_list(M);
        [] -> filename:rootname(filename:basename(Path))
    end.

%%====================================================================
%% Form processing — extracts definitions
%%====================================================================

process_forms(Module, Forms) ->
    lists:foldl(
        fun(Form, {OAcc, SAcc}) ->
            {Os, Ss} = process_form(Module, Form),
            {OAcc ++ Os, SAcc ++ Ss}
        end,
        {[], []},
        Forms
    ).

%% Function definition
process_form(Module, {function, Anno, Name, Arity, Clauses}) ->
    NameStr = atom_to_list(Name),
    Sym = fun_symbol(Module, NameStr, Arity),
    {L, C} = anno_loc(Anno),
    DefOcc = occ([L, C, L, C + length(NameStr)], Sym, 1),
    RefOccs = refs_in_clauses(Module, Clauses),
    {[DefOcc | RefOccs], [sym_info(Sym, 17, NameStr)]};   %% 17 = Function

%% -type Name() :: ...
process_form(Module, {attribute, Anno, type, {Name, _Type, _Vars}}) when is_atom(Name) ->
    NameStr = atom_to_list(Name),
    Sym = type_symbol(Module, NameStr),
    {L, C} = anno_loc(Anno),
    {[occ([L, C, L, C + length(NameStr)], Sym, 1)], [sym_info(Sym, 55, NameStr)]};  %% 55 = Type

%% -opaque Name() :: ...
process_form(Module, {attribute, Anno, opaque, {Name, _Type, _Vars}}) when is_atom(Name) ->
    NameStr = atom_to_list(Name),
    Sym = type_symbol(Module, NameStr),
    {L, C} = anno_loc(Anno),
    {[occ([L, C, L, C + length(NameStr)], Sym, 1)], [sym_info(Sym, 55, NameStr)]};  %% 55 = Type

%% -record(Name, {...})
process_form(Module, {attribute, Anno, record, {Name, _Fields}}) when is_atom(Name) ->
    NameStr = atom_to_list(Name),
    Sym = record_symbol(Module, NameStr),
    {L, C} = anno_loc(Anno),
    {[occ([L, C, L, C + length(NameStr)], Sym, 1)], [sym_info(Sym, 49, NameStr)]};  %% 49 = Struct

process_form(_Module, _Form) ->
    {[], []}.

%%====================================================================
%% Reference extraction — walks expression AST
%%====================================================================

refs_in_clauses(Module, Clauses) ->
    lists:flatmap(fun(Clause) -> refs_in_clause(Module, Clause) end, Clauses).

refs_in_clause(Module, {clause, _Anno, Patterns, Guards, Body}) ->
    refs_in_exprs(Module, Patterns) ++
    lists:flatmap(fun(G) -> refs_in_exprs(Module, G) end, Guards) ++
    refs_in_exprs(Module, Body).

refs_in_exprs(Module, Exprs) ->
    lists:flatmap(fun(E) -> refs_in_expr(Module, E) end, Exprs).

%% Local call: foo(...)
refs_in_expr(Module, {call, _Anno, {atom, FAnno, Fun}, Args}) ->
    NameStr = atom_to_list(Fun),
    Sym = fun_symbol(Module, NameStr, length(Args)),
    {L, C} = anno_loc(FAnno),
    [occ([L, C, L, C + length(NameStr)], Sym, 0) | refs_in_exprs(Module, Args)];

%% Remote call: mod:fun(...)
refs_in_expr(Module, {call, _Anno, {remote, _, {atom, _, Mod}, {atom, FAnno, Fun}}, Args}) ->
    NameStr = atom_to_list(Fun),
    Sym = fun_symbol(atom_to_list(Mod), NameStr, length(Args)),
    {L, C} = anno_loc(FAnno),
    [occ([L, C, L, C + length(NameStr)], Sym, 0) | refs_in_exprs(Module, Args)];

refs_in_expr(Module, {match, _Anno, Pat, Expr}) ->
    refs_in_exprs(Module, [Pat, Expr]);
refs_in_expr(Module, {op, _Anno, _Op, Left, Right}) ->
    refs_in_exprs(Module, [Left, Right]);
refs_in_expr(Module, {op, _Anno, _Op, Operand}) ->
    refs_in_expr(Module, Operand);
refs_in_expr(Module, {'case', _Anno, Expr, Clauses}) ->
    refs_in_expr(Module, Expr) ++ refs_in_clauses(Module, Clauses);
refs_in_expr(Module, {'if', _Anno, Clauses}) ->
    refs_in_clauses(Module, Clauses);
refs_in_expr(Module, {'receive', _Anno, Clauses}) ->
    refs_in_clauses(Module, Clauses);
refs_in_expr(Module, {'receive', _Anno, Clauses, _Timeout, After}) ->
    refs_in_clauses(Module, Clauses) ++ refs_in_exprs(Module, After);
refs_in_expr(Module, {'try', _Anno, Body, Of, Catch, After}) ->
    refs_in_exprs(Module, Body) ++
    refs_in_clauses(Module, Of) ++
    refs_in_clauses(Module, Catch) ++
    refs_in_exprs(Module, After);
refs_in_expr(Module, {'fun', _Anno, {clauses, Clauses}}) ->
    refs_in_clauses(Module, Clauses);
refs_in_expr(Module, {named_fun, _Anno, _Name, Clauses}) ->
    refs_in_clauses(Module, Clauses);
refs_in_expr(Module, {block, _Anno, Exprs}) ->
    refs_in_exprs(Module, Exprs);
refs_in_expr(Module, {tuple, _Anno, Elems}) ->
    refs_in_exprs(Module, Elems);
refs_in_expr(Module, {cons, _Anno, Head, Tail}) ->
    refs_in_exprs(Module, [Head, Tail]);
refs_in_expr(Module, {lc, _Anno, Tmpl, Quals}) ->
    refs_in_expr(Module, Tmpl) ++ refs_in_quals(Module, Quals);
refs_in_expr(Module, {bc, _Anno, Tmpl, Quals}) ->
    refs_in_expr(Module, Tmpl) ++ refs_in_quals(Module, Quals);
refs_in_expr(Module, {mc, _Anno, Tmpl, Quals}) ->
    refs_in_expr(Module, Tmpl) ++ refs_in_quals(Module, Quals);
refs_in_expr(Module, {map, _Anno, Pairs}) ->
    refs_in_pairs(Module, Pairs);
refs_in_expr(Module, {map, _Anno, Expr, Pairs}) ->
    refs_in_expr(Module, Expr) ++ refs_in_pairs(Module, Pairs);
refs_in_expr(Module, {bin, _Anno, Elems}) ->
    lists:flatmap(
        fun({bin_element, _, Val, _, _}) -> refs_in_expr(Module, Val);
           (_) -> []
        end,
        Elems
    );
refs_in_expr(_Module, _) ->
    [].

refs_in_quals(Module, Quals) ->
    lists:flatmap(fun(Q) -> refs_in_qual(Module, Q) end, Quals).

refs_in_qual(Module, {generate, _Anno, Pat, Expr}) ->
    refs_in_exprs(Module, [Pat, Expr]);
refs_in_qual(Module, {b_generate, _Anno, Pat, Expr}) ->
    refs_in_exprs(Module, [Pat, Expr]);
refs_in_qual(Module, {m_generate, _Anno, Pat, Expr}) ->
    refs_in_exprs(Module, [Pat, Expr]);
refs_in_qual(Module, Filter) ->
    refs_in_expr(Module, Filter).

refs_in_pairs(Module, Pairs) ->
    lists:flatmap(
        fun({map_field_assoc, _, K, V}) -> refs_in_exprs(Module, [K, V]);
           ({map_field_exact, _, K, V}) -> refs_in_exprs(Module, [K, V]);
           (_) -> []
        end,
        Pairs
    ).

%%====================================================================
%% Helpers
%%====================================================================

anno_loc(Anno) when is_integer(Anno) ->
    {max(0, Anno - 1), 0};
anno_loc(Anno) ->
    Line = try erl_anno:line(Anno) - 1 catch _:_ -> 0 end,
    Col  = try
        case erl_anno:column(Anno) of
            undefined -> 0;
            C -> max(0, C - 1)
        end
    catch _:_ -> 0 end,
    {Line, Col}.

fun_symbol(Module, Name, Arity) ->
    lists:flatten(io_lib:format("scip-erlang . . . ~s/~s/~w.", [Module, Name, Arity])).

type_symbol(Module, Name) ->
    lists:flatten(io_lib:format("scip-erlang . . . ~s/~s().", [Module, Name])).

record_symbol(Module, Name) ->
    lists:flatten(io_lib:format("scip-erlang . . . ~s/#~s.", [Module, Name])).

occ(Range, Symbol, Role) ->
    #{range => Range, symbol => Symbol, role => Role}.

sym_info(Symbol, Kind, Display) ->
    #{symbol => Symbol, kind => Kind, display => Display}.

progress(Event, Path) ->
    io:format(standard_error,
        "{\"type\":\"progress\",\"event\":\"~s\",\"path\":\"~s\"}~n",
        [Event, Path]).

%%====================================================================
%% Protobuf encoding — minimal implementation for SCIP wire format
%%====================================================================

%% Encode an unsigned varint (little-endian, 7 bits per byte, MSB continuation).
varint(N) when N >= 0, N < 128 -> <<N>>;
varint(N) when N >= 0 ->
    <<((N band 127) bor 128), (varint(N bsr 7))/binary>>.

%% Protobuf field key: (field_number << 3) | wire_type
key(Field, Wire) -> varint((Field bsl 3) bor Wire).

%% Wire type 2: length-delimited (strings, bytes, embedded messages, packed).
len_field(Field, Data) when is_binary(Data) ->
    <<(key(Field, 2))/binary, (varint(byte_size(Data)))/binary, Data/binary>>;
len_field(Field, IoList) ->
    len_field(Field, iolist_to_binary(IoList)).

str_field(Field, S) when is_list(S) -> len_field(Field, list_to_binary(S));
str_field(Field, B)                  -> len_field(Field, B).

%% Wire type 0: varint (enums, int32).
enum_field(Field, V) ->
    <<(key(Field, 0))/binary, (varint(V))/binary>>.

%% Packed repeated int32 (range fields).
packed_field(Field, Ints) ->
    Payload = iolist_to_binary([varint(I) || I <- Ints]),
    len_field(Field, Payload).

%%--------------------------------------------------------------------
%% SCIP message encoders
%%
%% Proto field numbers come from:
%%   https://github.com/sourcegraph/scip/blob/main/scip.proto
%%--------------------------------------------------------------------

encode_tool_info() ->
    iolist_to_binary([
        str_field(1, "cog-erlang"),   %% name
        str_field(2, "0.1.0")         %% version
    ]).

%% Index.metadata (field 1)
encode_metadata() ->
    iolist_to_binary([
        enum_field(1, 0),                         %% version = UnspecifiedProtocolVersion
        len_field(2, encode_tool_info()),          %% tool_info
        enum_field(4, 1)                          %% text_document_encoding = UTF8
    ]).

%% Occurrence (field 4 inside Document)
%%   field 1 = range (packed repeated int32)  [startLine, startChar, endLine, endChar]
%%   field 3 = symbol (string)
%%   field 4 = symbol_roles (int32): 1 = definition, 0 = reference (omit)
encode_occ(#{range := Range, symbol := Sym, role := Role}) ->
    iolist_to_binary([
        packed_field(1, Range),
        str_field(3, Sym),
        case Role of 0 -> <<>>; R -> enum_field(4, R) end
    ]).

%% SymbolInformation (field 5 inside Document)
%%   field 1 = symbol (string)
%%   field 5 = kind (SymbolKind enum)
%%   field 6 = display_name (string)
encode_sym(#{symbol := Sym, kind := Kind, display := Display}) ->
    iolist_to_binary([
        str_field(1, Sym),
        enum_field(5, Kind),
        str_field(6, Display)
    ]).

%% Document (field 3 inside Index)
%%   field 1 = relative_path
%%   field 2 = language
%%   field 4 = occurrences (repeated Occurrence)
%%   field 5 = symbols     (repeated SymbolInformation)
encode_doc(#{path := Path, lang := Lang, occs := Occs, syms := Syms}) ->
    iolist_to_binary([
        str_field(1, Path),
        str_field(2, Lang),
        [len_field(4, encode_occ(O)) || O <- Occs],
        [len_field(5, encode_sym(S)) || S <- Syms]
    ]).

%% Index (top-level message)
%%   field 1 = metadata
%%   field 3 = documents (repeated Document)
encode_index(Documents) ->
    iolist_to_binary([
        len_field(1, encode_metadata()),
        [len_field(3, encode_doc(D)) || D <- Documents]
    ]).
