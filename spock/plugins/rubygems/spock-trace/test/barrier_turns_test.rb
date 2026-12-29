# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/spock-trace"

class BarrierTurnsTest < Minitest::Test
  def test_barrier_gives_a_ready_peer_the_second_turn
    barrier = Spock::Dst::Barrier.new
    barrier.spawn(:a) { |p| 3.times { p.yield } }
    barrier.spawn(:b) { :finished }

    2.times { barrier.step }
    assert_equal %i[a b], barrier.order
  end

  def test_barrier_rotates_past_waiting_finished_and_failed_peers
    barrier = Spock::Dst::Barrier.new
    barrier.spawn(:a) { |p| 2.times { p.yield } }
    barrier.spawn(:waiting) { |p| p.arrive(:end) }
    barrier.spawn(:finished) { :ok }
    barrier.spawn(:failed) { raise "boom" }
    barrier.spawn(:b) { |p| 2.times { p.yield } }

    results = barrier.run(capture_errors: true)
    assert_equal %i[a waiting finished failed b a b a b waiting], barrier.order
    assert_equal :ok, results[:finished]
    assert_equal "boom", barrier.errors[:failed].message
  end

  def test_barrier_honors_release_order_before_resuming_round_robin
    barrier = Spock::Dst::Barrier.new
    barrier.spawn(:a) do |p|
      p.yield
      p.arrive(:sync)
      p.yield
    end
    barrier.spawn(:b) do |p|
      p.arrive(:sync)
      p.yield
    end

    barrier.run
    assert_equal %i[a b], barrier.release_order(:sync)
    assert_equal %i[a b a a b a b], barrier.order
  end

  def test_barrier_keeps_seeded_picks_and_shuffled_release_priority
    barrier = Spock::Dst::Barrier.new(rng: Spock::Dst::Rng.new(0))
    %i[a b].each do |name|
      barrier.spawn(name) do |p|
        p.arrive(:sync)
        p.yield
      end
    end

    barrier.run
    assert_equal %i[b a], barrier.release_order(:sync)
    assert_equal %i[a b b a b a], barrier.order
  end

  def test_barrier_rejects_an_empty_run_with_required_parties
    barrier = Spock::Dst::Barrier.new(1)
    assert_raises(Spock::Dst::Error) { barrier.run }
    barrier.spawn(:a) { :ok }
    assert_equal({ a: :ok }, barrier.run)
  end

  def test_barrier_allows_an_unconfigured_empty_run
    assert_equal({}, Spock::Dst::Barrier.new.run)
  end
end
