import Critical.TransitMomentRows

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set
open scoped FixedMass NNReal InnerProductSpace
local instance transitMomentGridInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
namespace Gauge.Strip
open Alarm.OffBall
open scoped MeasureTheory ProbabilityTheory

variable [StandardBorelSpace Ω] [Nonempty Ω]
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (m : Method q.setup) (i : Cutoff)
  {τ R e H : ℝ} (r : Seed.Mesh q.setup N τ) {j n b : ℕ}

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem colors (hj : j < r.k) (hn : 0 < n) (hr : 0 < R)
    (hb : 2*(2*R + m.padding φ i r j) ≤ (b:ℝ)/(n:ℝ))
    (F : Cubes n → (ℕ → Ω) → ℝ) (hf : ∀ u, Measurable (F u))
    (hc : ∀ u z, |F u z| ≤ H)
    (hl : ∀ u z z', (∀ a, ∀ x ∈ testing R (unitCoarseGridCentre n u),
       (m.data W φ i r j (restore W z) a x).re = (m.data W φ i r j (restore W z') a x).re) →
        |F u z - F u z'| ≤ e) :
    ∃ (c : Cubes n → Fin ((2*b+1)^4)) (G : Cubes n → (ℕ → Ω) → ℝ),
      (∀ k, iIndepFun (fun u : {u // c u = k} => G u.1) ν₀) ∧
      (∀ u, Measurable (G u)) ∧ (∀ u z, |G u z| ≤ H) ∧
      (∀ᵐ z ∂ν₀, ∀ u, |F u z - G u z| ≤ e) ∧
      (∀ u, (∫ z, G u z ∂ν₀) = ∫ z, F u z ∂ν₀) := by
  let T := m.data W φ i r j
  let X (u : Cubes n) := completeAt j (unitCoarseGridCentre n u) R
  let Y (u : Cubes n) := X u ∘ T ∘ restore W
  have ht := m.data_measurable W φ i r j
  have hy (u) : Measurable (Y u) :=
    (completeAt_measurable _ _ _).comp (ht.comp (restore_measurable W))
  have hs (u) : MeasurableSet {p : Tape j × (ℕ → Ω) | Y u p.2 = p.1} :=
    ((hy u).comp measurable_snd).stronglyMeasurable.measurableSet_eq_fun
      measurable_fst.stronglyMeasurable
  have he (u) (z z') (h : Y u z = Y u z') : |F u z - F u z'| ≤ e := by
    refine hl u z z' ?_
    intro a x hx
    have H (z) : (Y u z a x).re = (T (restore W z) a x).re := by
      exact congrArg (fun f : RegionalNoiseSample (testing R (unitCoarseGridCentre n u)) =>
        f ⟨x,hx⟩) (congrFun (completeAt_inside j _ hr (T (restore W z))) a)
    exact (H z).symm.trans ((congrArg (fun f : Tape j => (f a x).re) h).trans (H z'))
  choose V hm hbound hl' hmean using fun u =>
    localize (ν₀) (Y u) (F u) (hy u) (hf u) (hs u) (hc u) (he u)
  obtain ⟨c,hc'⟩ := grid_independent W φ m i r hj hn hr hb V hm
  refine ⟨c,fun u => V u ∘ Y u,?_,fun u => (hm u).comp (hy u),
    fun u z => hbound u _,ae_all_iff.mpr hl',hmean⟩
  intro k
  exact restored (ht.comp (restore_measurable W)) ht (m.restore_law W φ i r j)
    (X := fun u : {u // c u = k} => V u.1 ∘ X u.1)
    (fun u => (hm _).comp (completeAt_measurable _ _ _)) (hc' k)

end Gauge.Strip
end Critical.Shield.Method.Vary
