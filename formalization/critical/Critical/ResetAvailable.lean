import Critical.ResetStages
import Critical.StripAlong

noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 70000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

theorem rolling_schedule (s : Gauge W φ m B N) (x : Trajectory.Body)
    (hl : N ≤ M) (hu : M ≤ (⌊N⌋₊:ℝ)+1) : Schedule W (s.rolling M x) ⌊N⌋₊ M := by
  have hh := s.start 0
  have hf := Nat.floor_le s.pos.le
  let p := s.rollingPoint M x
  refine ⟨micro_bottom hh.hl hh.hb hh.bottom hh.high,hl,?_,s.rolling_good.2.1.1,
    ?_,hf.trans hl,fun j z => ?_⟩
  · change M ≤ 2*N
    linarith only [s.large,hf,hu]
  · have := s.large
    linarith only [this,Nat.lt_floor_add_one N]
  exact Sync.update s.rolling_good.2.1.1 (Readout.reference p) (s.baseAt M x)
    W m s.grid j z

theorem actual_schedule (s : Gauge W φ m B M) (x : Trajectory.Body) :
    Schedule W (s.sample x) ⌊(s.sample x).i.length⌋₊ M := by
  have hh := s.start x
  let p := record s.pos x
  refine ⟨micro_bottom hh.hl hh.hb hh.bottom hh.high,le_rfl,?_,hh.good.2.1.1,
    ?_,?_,fun j z => ?_⟩
  · change M ≤ 2*M
    linarith only [s.pos]
  · rw [s.at_length]
    linarith only [s.large,Nat.lt_floor_add_one M]
  · rw [s.at_length]
    exact Nat.floor_le s.pos.le
  exact Sync.update hh.good.2.1.1 (Readout.reference p)
    (Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic) W m (s.mesh x) j z

theorem paid_record {L : ℝ} (h : AdmissibleRecord W φ q m L B J a)
    (hi : i ≤ a.r.k) (hs : priorSafe a P i) : Paid W a ⌊a.i.length⌋₊ i := by
  refine paid_of_safe hs ?_
  obtain ⟨N,p,r,h,_,_,_,_,hx,_,rfl⟩ := h
  intro j hj
  exact price_at r j (hj.trans_le hi) h.hl h.hb h.high h.offset hx

end Critical.Shield.Reset
