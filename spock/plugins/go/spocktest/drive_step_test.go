package spocktest_test

import (
	"bytes"
	"context"
	"encoding/json"
	"reflect"
	"strings"
	"testing"

	"github.com/leostera/spock/plugins/go/spocktest"
)

func TestServeDriveRejectsEmptyStepAction(t *testing.T) {
	t.Parallel()
	bad := []string{
		`{"op":"step"}`,
		`{"op":"step","action":null}`,
		`{"op":"step","action":""}`,
		`{"op":"step","action":"State::"}`,
	}
	input := strings.Join(bad, "\n") + `
{"op":"step","action":"State::reserve","args":[2,"A"]}
{"op":"step","action":"cancel"}
{"op":"quit"}
{"op":"step","action":"after_quit"}
`
	var calls []spocktest.StepRequest
	driver := spocktest.DriverFuncs{
		ResetFunc: func(spocktest.ResetRequest) (any, error) {
			t.Fatal("unexpected reset")
			return nil, nil
		},
		StepFunc: func(req spocktest.StepRequest) (any, error) {
			calls = append(calls, req)
			return map[string]string{"action": req.Action}, nil
		},
	}
	var out bytes.Buffer
	if err := spocktest.ServeDrive(context.Background(), strings.NewReader(input), &out, driver); err != nil {
		t.Fatal(err)
	}
	want := []spocktest.StepRequest{
		{Action: "reserve", RawAction: "State::reserve", Args: []json.RawMessage{[]byte("2"), []byte(`"A"`)}},
		{Action: "cancel", RawAction: "cancel"},
	}
	if !reflect.DeepEqual(calls, want) {
		t.Errorf("Step calls = %+v, want only %+v", calls, want)
	}

	lines := strings.Split(strings.TrimSuffix(out.String(), "\n"), "\n")
	if len(lines) != len(bad)+len(want) {
		t.Fatalf("expected one response per step before quit, got %q", lines)
	}
	for i, line := range lines {
		var reply struct {
			Error string            `json:"error"`
			State map[string]string `json:"state"`
		}
		if err := json.Unmarshal([]byte(line), &reply); err != nil {
			t.Fatalf("invalid response %q: %v", line, err)
		}
		if i < len(bad) {
			if reply.Error == "" || reply.State != nil {
				t.Errorf("%s: expected only an error, got %s", bad[i], line)
			}
		} else if action := want[i-len(bad)].Action; reply.Error != "" || reply.State["action"] != action {
			t.Errorf("%s: expected driver state, got %s", action, line)
		}
	}
}
