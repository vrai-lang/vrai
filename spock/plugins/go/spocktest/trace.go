package spocktest

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"sync"
)

// Trace records observed states and actions for a single execution attempt.
// Each recorded state is immediately JSON-serialized so subsequent mutations
// to caller-owned structs or maps cannot corrupt earlier observations.
// Trace is safe for concurrent use by multiple goroutines.
type Trace struct {
	mu    sync.Mutex
	lines [][]byte
}

// NewTrace creates an empty trace recorder.
func NewTrace() *Trace {
	return &Trace{}
}

// Init records the initial state observation. It must be the first record in
// the trace.
func (t *Trace) Init(state any) error {
	t.mu.Lock()
	defer t.mu.Unlock()
	if len(t.lines) > 0 {
		return errors.New("spocktest: Init must be called before any Step or Observe")
	}
	line, err := encodeLine("", nil, false, state)
	if err != nil {
		return fmt.Errorf("spocktest: init state: %w", err)
	}
	t.lines = append(t.lines, line)
	return nil
}

// Step records a named action and the post-state observed from the
// implementation. Optional positional action arguments follow state.
func (t *Trace) Step(action string, state any, args ...any) error {
	if action == "" {
		return errors.New("spocktest: action name must not be empty")
	}
	hasArgs := args != nil
	line, err := encodeLine(action, args, hasArgs, state)
	if err != nil {
		return fmt.Errorf("spocktest: step %q: %w", action, err)
	}
	t.mu.Lock()
	t.lines = append(t.lines, line)
	t.mu.Unlock()
	return nil
}

// Observe records an unlabeled state observation, letting `spock trace` infer
// which spec action (or hidden steps) produced it.
func (t *Trace) Observe(state any) error {
	line, err := encodeLine("", nil, false, state)
	if err != nil {
		return fmt.Errorf("spocktest: observe state: %w", err)
	}
	t.mu.Lock()
	t.lines = append(t.lines, line)
	t.mu.Unlock()
	return nil
}

// Len returns the number of recorded trace lines.
func (t *Trace) Len() int {
	t.mu.Lock()
	defer t.mu.Unlock()
	return len(t.lines)
}

// NDJSON returns the recorded trace encoded as newline-delimited JSON.
func (t *Trace) NDJSON() ([]byte, error) {
	t.mu.Lock()
	defer t.mu.Unlock()
	if len(t.lines) == 0 {
		return nil, errors.New("spocktest: trace has no observations")
	}
	var buf bytes.Buffer
	for _, line := range t.lines {
		buf.Write(line)
		buf.WriteByte('\n')
	}
	return buf.Bytes(), nil
}

func encodeLine(action string, args []any, includeArgs bool, state any) ([]byte, error) {
	if state == nil {
		return nil, errors.New("state must not be nil")
	}
	stateRaw, err := json.Marshal(state)
	if err != nil {
		return nil, err
	}
	trimmed := bytes.TrimSpace(stateRaw)
	if len(trimmed) == 0 || trimmed[0] != '{' {
		return nil, errors.New("state must serialize to a JSON object")
	}
	rec := make(map[string]any, 3)
	if action != "" {
		rec["action"] = action
		if includeArgs {
			rec["args"] = args
		}
	}
	rec["state"] = json.RawMessage(trimmed)
	line, err := json.Marshal(rec)
	if err != nil {
		return nil, err
	}
	// Distinct Go keys can marshal to the same JSON name. Check the bytes
	// we'll store so custom marshalers run only once.
	dec := json.NewDecoder(bytes.NewReader(line))
	dec.UseNumber()
	if err := checkUniqueKeys(dec); err != nil {
		return nil, err
	}
	return line, nil
}

// checkUniqueKeys consumes one JSON value, comparing decoded names per object.
func checkUniqueKeys(dec *json.Decoder) error {
	start, err := dec.Token()
	if err != nil {
		return err
	}
	if start != json.Delim('{') && start != json.Delim('[') {
		return nil
	}
	seen := make(map[string]struct{})
	for dec.More() {
		if start == json.Delim('{') {
			token, err := dec.Token()
			if err != nil {
				return err
			}
			key, ok := token.(string)
			if !ok {
				return errors.New("expected JSON object key")
			}
			if _, exists := seen[key]; exists {
				return fmt.Errorf("duplicate JSON object key %q", key)
			}
			seen[key] = struct{}{}
		}
		if err := checkUniqueKeys(dec); err != nil {
			return err
		}
	}
	_, err = dec.Token() // closing delimiter
	return err
}
