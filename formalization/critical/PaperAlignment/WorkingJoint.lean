import PaperAlignment.WorkingPhysical
import PaperAlignment.KineticBulk

/-! Working parameters in the fixed kinetic cube of the manuscript. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open Trajectory.FirstContact Trajectory.Body Method.Vary
open scoped FixedMass NNReal InnerProductSpace Matrix
set_option maxHeartbeats 890000
set_option maxRecDepth 3200

namespace Working
variable {β L J c g q x₀ r : ℝ} {M D : KineticMatrix}

open Alarm Method
open scoped FixedMass
local instance workingPairSiteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {B : ℝ} {a : Plan β} {m : Method a.setup}
  {x : Trajectory.Body}


def Model (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (B L c q : ℝ) (M : KineticMatrix)
    (p : Course (Space Ω) m) : Prop :=
  (∃ s : Gauge W φ m B L, (record s.pos (raw c q M)).c = c ∧ s.sample (raw c q M) = p) ∧
  p.Origin W φ (2+1) B ∧ p.i.length = L ∧ p.i.ε = Real.exp (-L) ∧
  p.i.variance = q ∧ p.x = offset L q M ∧
    ∃ h : matrixCube M (1/8), p.a = matrixHeat M h

theorem raw_model (s : Gauge W φ m B L) (hq : 0 < q)
    (hm : ∀ i j, M i j = M j i) (h : Region β J L (raw c q M)) :
    Model W φ B L c q M (s.sample (raw c q M)) := by
  obtain ⟨hl,he,hv,hx,hg⟩ := h.data s
  refine ⟨⟨s,(values s.pos _ h.toInside).1,rfl⟩,h.origin s,hl,he,hv.trans (Real.sq_sqrt hq.le),?_,?_⟩
  · rw [hx,raw_clock hm hq,offset]
  · have hb : ∃ t : matrixCube (G (raw c q M)) (1/8),
        (s.sample (raw c q M)).a = matrixHeat _ t := ⟨_,hg⟩
    rwa [raw_matrix hm] at hb

theorem working_pair (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : 0 < β) (hb : β ≤ 1) (hJ : 0 ≤ J) (h₀ : x₀ ≤ β/1000) :
    ∀ᶠ B in atTop, ∀ (a : Plan β) (m : Method a.setup), β ≤ 10*a.δ →
    ∀ᶠ n : ℕ in atTop, ∀ {L : ℝ}, (n:ℝ) ≤ L → L ≤ n+1 →
    ∃ s : Gauge W φ m B L, ∀ {c q : ℝ} {M D : KineticMatrix}, Pair n M D → 0 < q →
      |c-1| ≤ J*q/(Real.exp (-L))^2 →
      (|offset L q M| ≤ x₀ ∨ |offset L q D| ≤ x₀) →
      Model W φ B L c q M (s.sample (raw c q M)) ∧
      Model W φ B L c q D (s.sample (raw c q D)) := by
  filter_upwards [Gauge.exists_large (β := β) W φ] with B he
  intro a m hd
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he a m hd)
  filter_upwards [pair_region hβ hb hJ h₀,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop N)] with n hn hn'
  intro L hL hL'
  obtain ⟨s⟩ := hN L (hn'.trans hL)
  refine ⟨s,?_⟩
  intro c q M D h hq hc hx
  obtain ⟨h₁,h₂⟩ := hn hL hL' h hq hc hx
  exact ⟨raw_model s hq h.symm h₁,raw_model s hq h.symmetric h₂⟩

end Working
end Critical.Shield.Prescribed
