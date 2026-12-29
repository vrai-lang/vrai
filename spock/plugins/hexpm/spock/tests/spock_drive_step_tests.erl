-module(spock_drive_step_tests).

-include_lib("eunit/include/eunit.hrl").

invalid_step_test_() ->
    BadArgs = [#{action => <<"State::inc">>, args => A} || A <- [null, #{}, <<"2">>, 2, true]],
    BadActions = [#{action => A, args => [2]} || A <- [<<>>, <<"State::">>, null, 2, [], #{}]],
    [
        {binary_to_list(Line), ?_test(reject_then_increment(Line))}
     || Fields <- BadArgs ++ BadActions ++ [#{}],
        Line <- [iolist_to_binary(json:encode(Fields#{op => step}))]
    ].

reject_then_increment(Line) ->
    Ref = make_ref(),
    Callbacks = counter(Ref),
    {reply, Reply, Ctx} = spock_drive:handle_line(Line, 10, Callbacks),
    ?assertMatch(#{<<"error">> := Error} when is_binary(Error), Reply),
    ?assertEqual(1, map_size(Reply)),
    ?assertEqual(10, Ctx),
    ?assertEqual(none, next_call(Ref)),

    Good = ~b({"op":"step","action":"State::inc","args":[2]}),
    ?assertEqual({reply, #{<<"state">> => #{<<"n">> => 12}}, 12},
                 spock_drive:handle_line(Good, Ctx, Callbacks)),
    ?assertEqual({<<"inc">>, [2], 10}, next_call(Ref)),
    ?assertEqual(none, next_call(Ref)).

omitted_args_and_qualified_action_test() ->
    Ref = make_ref(),
    Callbacks = counter(Ref),
    Line = ~b({"op":"step","action":"State::inc"}),
    {reply, #{<<"state">> := #{<<"n">> := 11}}, Ctx} =
        spock_drive:handle_line(Line, 10, Callbacks, #{strip_prefix => false}),
    ?assertEqual({<<"State::inc">>, [], 10}, next_call(Ref)),
    ?assertEqual({quit, 11}, spock_drive:handle_line(~b({"op":"quit"}), Ctx, Callbacks)),
    ?assertEqual(none, next_call(Ref)).

counter(Ref) ->
    Owner = self(),
    #{
        reset => fun() -> {#{n => 10}, 10} end,
        step => fun(Action, Args, N) ->
            Owner ! {Ref, {Action, Args, N}},
            Delta = case Args of [D] when is_integer(D) -> D; _ -> 1 end,
            {#{n => N + Delta}, N + Delta}
        end
    }.

next_call(Ref) ->
    receive
        {Ref, Call} -> Call
    after 0 -> none
    end.
