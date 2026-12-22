import Critical.AlarmLocalBlock

/-! No strong convergence or prescribed multiplier for the positive
sandwiches. Each compact test is detected through the original mask.
All weak source terms are chosen together. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


abbrev Beam := EuclideanRealL2 →L[ℝ] UnitTorusL2

structure Factors (b : Sparse W v z) (d : ℕ) where
  V : ℕ → ℕ × ℕ → Beam
  K : ℝ
  pos : 0 ≤ K
  size : ∀ i, ∀ᶠ p in rareIteratedLimit,
    ‖V i p‖ ≤ K / (shrink q*shrink q^(d+i))
  cut : ∀ i (c : Lens), ∃ R : ℕ × ℕ → UnitTorusL2 → UnitTorusL2,
    (∀ p x y, ⟪R p x,y⟫_ℝ = ⟪x,R p y⟫_ℝ) ∧
    (∀ k, Tendsto (fun p => V i p (c.act k)-R p (V i p k)) rareIteratedLimit (𝓝 0)) ∧
    (∀ k, ∀ᶠ p in rareIteratedLimit, R p (V i p k) ≠ 0 →
      ∃ x, c.cut x ≠ 0 ∧ (v p.2).plate W (b.regular p.2) (z p.2) (d+i) x ≠ 0)

def branch : Filter (ℕ × ℕ) := Ultrafilter.of rareIteratedLimit

instance : NeBot branch := by unfold branch; infer_instance

theorem finer : branch ≤ rareIteratedLimit := Ultrafilter.of_le _

namespace Factors
variable {b : Sparse W v z} (a : Factors b d)

def gram (u k : EuclideanRealL2) (i : ℕ) (p : ℕ × ℕ) :=
  ⟪a.V i p k,a.V i p u⟫_ℝ

theorem limit (u : EuclideanRealL2) :
    ∃ c : Cloud, ∀ k i, Tendsto (a.gram u k.asLp i) branch (𝓝 (c.charge u k i)) := by
  let C (i : ℕ) := a.K / (shrink q*shrink q^(d+i))
  have hp (i) : 0 ≤ C i := div_nonneg a.pos
    (mul_pos (shrink_pos q) (pow_pos (shrink_pos q) _)).le
  have hv (i) : ∀ᶠ p in branch, ‖a.V i p‖ ≤ C i := (a.size i).filter_mono finer
  choose Y hy using fun i => LocalOrder.weak (Ultrafilter.of rareIteratedLimit)
    (a.V i) u (hp i) (hv i)
  have ho (i : ℕ) : LocalOrder u (Y i) (a.K^2/(shrink q*shrink q^(d+i))^2) := by
    rw [← div_pow]
    refine LocalOrder.localize (hp i) (hv i) (hy i) ?_
    intro c
    obtain ⟨R,hs,hc,_⟩ := a.cut i c
    exact ⟨R,hs,fun k => (hc k).mono_left finer⟩
  have hs (i : ℕ) : Sees b branch (d+i) (Y i) := by
    intro c hh
    obtain ⟨R,hs,hc,hv'⟩ := a.cut i c
    have hu := LocalOrder.detect (hv i) (hy i) c hh R hs (fun k => (hc k).mono_left finer)
    exact hu.mp ((hv' u).filter_mono finer)
  obtain ⟨c,hc⟩ := b.sources finer u Y d (sq_nonneg _) ho hs
  exact ⟨c,fun k i => by rw [hc]; exact hy i k.asLp⟩

end Factors
end Critical.Shield.Alarm
