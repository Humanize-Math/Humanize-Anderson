import PaperAlignment.CommonRead

/-! A choice of either of the two integer strips, separately on each side.
Both the compatibility and the activation charges are proved below. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}


/-- The mesh may come from the preceding strip at a shared endpoint. -/
def StripChoice (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M : ℝ)
    (x : Trajectory.Body) (a : Course (Space Ω) m) : Prop :=
  (∃ v : Gauge W φ m B M, a = v.sample x) ∨
    ∃ (N : ℝ) (s : Gauge W φ m B N), M = (⌊N⌋₊:ℝ)+1 ∧ a = s.rolling M x

theorem StripChoice.origin (h : StripChoice W φ m B M x a)
    (v : Gauge W φ m B M) :
    a.a = (v.sample x).a ∧ a.pre 0 = (v.sample x).pre 0 ∧
    (v.sample x).τ ≤ a.τ ∧ a.τ ≤ 9*(v.sample x).τ := by
  rcases h with ⟨s,rfl⟩|⟨N,s,he,rfl⟩
  · have hh := (Real.exp_pos _).trans_le (actual_schedule s x).bottom
    exact ⟨rfl,rfl,le_rfl,le_mul_of_one_le_left hh.le (by norm_num)⟩
  have hl := (Nat.lt_floor_add_one N).le.trans_eq he.symm
  obtain ⟨_,ha,_⟩ := clocks s v x hl he.le
  refine ⟨ha.symbol,ha.start,?_,ha.time⟩
  change micro (2+1) B (record v.pos x).i ≤ s.startTime
  rw [Gauge.startTime,micro,micro,record_length,record_length]
  have h₀ := (s.start 0).hb
  have hl' : (⌊N⌋₊:ℝ) ≤ ⌊M⌋₊ := by exact_mod_cast Nat.floor_mono hl
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hl'])) (by positivity)

theorem StripChoice.pair (h : StripChoice W φ m B M x a) {x' : Trajectory.Body}
    (h' : StripChoice W φ m B M x' b) (v : Gauge W φ m B M)
    (hx : Trajectory.Body.Safe β J M x) (hx' : Trajectory.Body.Safe β J M x')
    (he : x.2 = x'.2) : Common a b |x.1-x'.1| := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.origin v
  obtain ⟨g₁,g₂,g₃,g₄⟩ := h'.origin v
  obtain ⟨hf,hg,ht⟩ := actual_start v v hx hx' he
  refine ⟨h₁.trans (hf.trans g₁.symm),abs_nonneg _,?_,?_,?_⟩
  · rw [h₂,g₂]
    exact hg
  · linarith only [ht,h₄,g₃]
  · linarith only [ht,g₄,h₃]

variable {A : ℝ}

theorem StripChoice.control (h : StripChoice W φ m B M x a)
    (hv : ∀ l ≥ M-1, Available W φ m B J A l)
    (hx : Trajectory.Body.Safe β J M x)
    (hf : Face a t i) (ht : t ≤ -β*M) (hc : StrictPrefix a P i t A) :
    ∃ (n : ℝ) (y : Contact (Space Ω) β), Schedule W a n M ∧ Paid W a n i ∧
      Solution a i t y ∧ Screen.Near y.a β ∧
      Chargeable (supply P) y.response a.τ (2/β) β M ∧
      Chargeable (supply P) y.fixedResponse a.τ (4/β) β M := by
  have av := hv M (by linarith only)
  rcases h with ⟨s,rfl⟩|⟨N,s,he,rfl⟩
  · obtain ⟨y,hy⟩ := actual_on s hx hf
    obtain ⟨hp,hh⟩ := av.past s hx hf (.inl hc)
    have hn : Screen.Near y.a β := by
      rw [hy.symbol,← (s.rolling_sync s x le_rfl rfl).symbol]
      exact rolling_near s le_rfl hx av.small
    exact ⟨_,y,actual_schedule s x,paid_record (s.valid hx) hf.bound hp,hy,hn,
      charge_rms hy.response (hh y hy).1,charge_rms (hy.fixed_bound hn) (hh y hy).2⟩
  have hl := (Nat.lt_floor_add_one N).le.trans_eq he.symm
  have hh : M-1 ≤ N := by linarith only [he,Nat.floor_le s.pos.le]
  obtain ⟨d⟩ := Reset.select s he (fun l h => hv l (hh.trans h)) hx ht hf (.inl hc)
  obtain ⟨y,hy⟩ := rolling_on s hx hl he.le hf
  have hn : Screen.Near y.a β := by
    rw [hy.symbol]
    exact rolling_near s hl hx av.small
  exact ⟨_,y,rolling_schedule s x hl he.le,d.paid_end hf.bound,hy,hn,
    d.managed hf y hy,d.fixed hf hy hn⟩

end Critical.Shield.Reset
