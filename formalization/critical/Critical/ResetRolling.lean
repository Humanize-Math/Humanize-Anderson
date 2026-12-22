import Critical.ResetStages
import Critical.ResetContact

/-! Move the mask cost and the solution estimates to another
truncation of the same integer window, strictly before its final
radius. -/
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
variable {t τ τ' n' : ℝ} {b : Course (Space Ω) m}
private theorem strict_arc (r : Mesh q.setup N τ) (p : Mesh q.setup M τ')
    (he : τ = τ') (hj : j ≤ r.k) (ht : t ∈ r.arc j)
    (hu : t < r.logPoint r.k) (hv : t < p.logPoint p.k) :
    j ≤ p.k ∧ t ∈ p.arc j ∧ ∀ l ≤ j, r.t l = p.t l := by
  subst τ'
  have hr : j < r.k := hj.lt_of_ne (by
    intro heq
    subst j
    exact (not_le.mpr hu) ht.1)
  have hp : j < p.k := lt_of_not_ge fun h =>
    (not_le.mpr hv) (((p.log_before r le_rfl (h.trans_lt hr)).trans (r.logPoint_mono h)).trans ht.1)
  refine ⟨hp.le,⟨(p.log_before r hp.le hr).trans ht.1,?_⟩,fun l hl =>
    le_antisymm (r.clock_before p (hl.trans hj) (hl.trans_lt hp))
      (p.clock_before r (hl.trans hp.le) (hl.trans_lt hr))⟩
  rcases eq_or_lt_of_le (show j+1 ≤ p.k from hp) with h|h
  · rw [h]
    exact hv.le
  exact ht.2.trans (r.log_before p hr h)


private theorem decision_eq (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (a b : RealAxis.HeatSymbol) (j : ℕ)
    {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (x y : Sample (Space Ω))
    (he : a = b) (hu : t = t') (hn : n = n') (hv : x = y) :
    Sync.decision W m a j ht n x = Sync.decision W m b j ht' n' y := by
  subst b t' n' y
  rfl

theorem transfer_paid (he : Sync a b) (hn : n = n') (ht : ∀ l ≤ i, a.r.t l = b.r.t l)
    (h : Paid W b n' i) : Paid W a n i := by
  intro j hj
  have hh : (sheet W a n j).m = (sheet W b n' j).m :=
    decision_eq W m a.a b.a j (a.r.pos _) (b.r.pos _) (a.pre j) (b.pre j)
      he.symbol (ht _ hj) hn (he.phase _ (fun l hl => ht l (hl.trans hj.le)))
  rw [hh,ht _ hj]
  exact h j hj

theorem transfer_solution {y : Contact (Space Ω) β}
    (he : Sync a b) (ht : ∀ l ≤ i, a.r.t l = b.r.t l)
    (h : Solution a i t y) : Solution b i t y :=
  ⟨h.symbol.trans he.symbol,h.phase.trans (he.phase i ht),h.time,h.short,h.unit,h.potential⟩

theorem rolling_face (s : Gauge W φ m B N) (s' : Gauge W φ m B M) (x : Trajectory.Body)
    (hl : N ≤ M) (he : ⌊M⌋₊ = ⌊N⌋₊) (hy : t < -β*M)
    (h : Face (s.rolling M x) t i) :
    Face (s'.sample x) t i ∧ ∀ l ≤ i, (s.rolling M x).r.t l = (s'.sample x).r.t l := by
  have hr : t < (s.rolling M x).r.logPoint (s.rolling M x).r.k := by
    rw [final_radius]
    exact hy.trans_le (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr q.setup.beta.le))
  have hp : t < (s'.sample x).r.logPoint (s'.sample x).r.k := by
    rw [final_radius]
    exact hy
  obtain ⟨hi,hx,h'⟩ := strict_arc (s.rolling M x).r (s'.sample x).r
    (s.rolling_sync s' x hl he).start h.bound h.inside hr hp
  exact ⟨⟨hi,hx⟩,h'⟩

end Critical.Shield.Reset
