import Critical.TransitArcMeanGap

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local notation "ν₁" => (volume : Measure UnitTorus)
local notation "I" => Grid 4
local instance arcMeanGateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcMeanGateSpace : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm.OffBall.Source Tangent.Even
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q U V : Ω → Op} {r w t A B C γ : ℝ} {a L : Coordinates.Kinetic}
  {x y : UnitTorus} {f : I → ℝ}


variable {hr : 0 < r}


variable {D α β : ℝ} {a' : Coordinates.Kinetic}


theorem barrier_sub (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hb : ‖a'‖ ≤ 1/8) :
    barrier t a - barrier t a' = harmonics (stripValue t a - stripValue t a') := by
  have hh := stripValue_sum ht ha
  have hh' := stripValue_sum ht hb
  have hs : Summable (stripValue t a - stripValue t a') := hh.sub hh'
  unfold barrier
  apply ContinuousLinearMap.ext
  intro u
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [ContinuousLinearMap.sub_apply,map_sub]
  change ((torusOperatorFourierBasis 1).repr (harmonics (stripValue t a) u)) k -
    ((torusOperatorFourierBasis 1).repr (harmonics (stripValue t a') u)) k = _
  rw [harmonics_repr hh,harmonics_repr hh',harmonics_repr hs]
  simp only [Pi.sub_apply,Complex.ofReal_sub,sub_mul]

theorem OuterGate.difference {D : ℝ} (h : OuterGate hr U w B γ) (g : OuterGate hr V w B γ)
    (hq : StronglyMeasurable Q) (hu : Across μ hr Q x y w γ A)
    (hw : 0 < w) (hc : edgeBound γ C) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hC : 0 ≤ C) (hd : C*B*A + C*B*((1+C*B)*A) ≤ D) :
    EntryPrice μ hr (fun v => (1 + U v * padded hr 1) * Q v * (1 + padded hr 1 * V v) - Q v)
      x y D := by
  let R := fun v => (1 + U v * padded hr 1) * Q v
  have hm : StronglyMeasurable R :=
    (stronglyMeasurable_const.add (h.read.mul stronglyMeasurable_const)).mul hq
  have hl : EntryPrice μ hr (fun v => U v * padded hr 1 * Q v) x y (C*B*A) := by
    refine h.left hq ?_ hw hc ha hb
    intro z
    obtain ⟨d,hz,he⟩ := hu z y
    exact ⟨_,hz,by simpa [edge] using he⟩
  have hv : EntryPrice μ hr (fun v => R v * padded hr 1 * V v) x y (C*B*((1+C*B)*A)) := by
    refine g.right hm ?_ hw hc (by positivity) hb
    intro l
    have hp : 0 < edge γ w y l := Real.exp_pos _
    refine ⟨_,h.pass_left hq (A:=A / edge γ w y l) ?_ hw hc (by positivity) hb,?_⟩
    · intro z
      obtain ⟨d,hd,he⟩ := hu z l
      refine ⟨d,hd,(le_div_iff₀ hp).mpr ?_⟩
      exact le_trans (le_of_eq (by ring)) he
    exact le_of_eq (by field_simp)
  refine Bound.mono (hl.add hv (V:=fun v =>
    (1+U v*padded hr 1)*Q v*(1+padded hr 1*V v)-Q v) ?_) hd
  intro v
  dsimp only [R]
  rw [mul_add,mul_one,← mul_assoc _ (padded hr 1) (V v),add_sub_right_comm,add_mul,one_mul,add_sub_cancel_left]

end Critical.LinearFlow.Meter
