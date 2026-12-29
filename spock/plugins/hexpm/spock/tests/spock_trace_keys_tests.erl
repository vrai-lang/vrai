-module(spock_trace_keys_tests).

-include_lib("eunit/include/eunit.hrl").

colliding_trace_keys_test_() ->
    Trace = spock:new(#{n => 0}),
    [
        ?_assertError({badarg, {duplicate_trace_key, <<"n">>}}, Build(maps:from_list(Pairs)))
     || Pairs <- [
            [{n, 1}, {<<"n">>, 2}],
            [{<<"n">>, 1}, {n, 2}],
            [{n, 1}, {<<"n">>, 1}],
            [{<<"n">>, 1}, {n, 1}]
        ],
        Build <- [
            fun spock:new/1,
            fun(M) -> spock:init(spock:new(), M) end,
            fun(M) -> spock:step(Trace, tick, M) end,
            fun(M) -> spock:step(Trace, tick, #{items => [M]}, []) end,
            fun(M) -> spock:observe(Trace, #{nested => M}) end,
            fun(M) -> spock:step(Trace, tick, #{}, [#{items => [[M]]}]) end
        ]
    ].

top_level_struct_keeps_regular_fields_test() ->
    State = #{'__struct__' => 'Elixir.State', n => 1, <<"n">> => 2},
    ?assertError({badarg, {duplicate_trace_key, <<"n">>}}, spock:new(State)).

distinct_keys_and_separate_objects_roundtrip_test() ->
    T0 = spock:new(#{n => 1, <<"N">> => 2}),
    T1 = spock:step(T0, tick, #{<<"n">> => 3}, [#{n => 4}, #{<<"n">> => 5}]),
    T2 = spock:observe(T1, #{n => #{<<"n">> => 6}}),
    ?assertEqual([
        #{<<"state">> => #{<<"n">> => 1, <<"N">> => 2}},
        #{
            <<"action">> => <<"tick">>,
            <<"state">> => #{<<"n">> => 3},
            <<"args">> => [#{<<"n">> => 4}, #{<<"n">> => 5}]
        },
        #{<<"state">> => #{<<"n">> => #{<<"n">> => 6}}}
    ], records(T2)).

filtered_entries_do_not_collide_test() ->
    Collision = #{n => 1, <<"n">> => 2},
    State = #{
        '__struct__' => 'Elixir.State',
        <<"__struct__">> => 3,
        42 => Collision,
        n => self(), <<"n">> => 4,
        m => 5, <<"m">> => <<255>>,
        nested => Collision#{'__struct__' => 'Elixir.Nested'},
        items => [Collision, make_ref()]
    },
    T = spock:step(spock:new(), tick, State, [self(), Collision]),
    ?assertEqual([#{
        <<"action">> => <<"tick">>,
        <<"state">> => #{<<"__struct__">> => 3, <<"n">> => 4, <<"m">> => 5},
        <<"args">> => []
    }], records(T)).

records(Trace) ->
    [json:decode(Line) || Line <- binary:split(spock:to_ndjson(Trace), <<"\n">>, [global, trim])].
