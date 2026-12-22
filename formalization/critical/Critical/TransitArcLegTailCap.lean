import Critical.TransitArcLegTailFree
import Critical.TransitArcLegTailScale
import Critical.TransitArcLegTransfer
import Critical.TransitArcShapeValue
import Critical.TransitArcReplayRapid

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 380000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcTailCapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcTailCapSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Trajectory.Body Trajectory.FirstContact.Outer.Residual
variable {x a : Coordinates.Kinetic} {t w C κ : ℝ}


variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample (ℕ → Ω)}
  {δ B D α β : ℝ} {M U : Op} {p q : UnitTorus}

theorem difference_cap (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hw : 0 < w)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hr : 0 < t/512)
    (h₁ : ‖physicalHeatSmoothedKernel hr M (p,q)‖ ≤ C/t * Real.exp (-α*(dist p q/w)))
    (h₂ : ‖physicalHeatSmoothedKernel hr U (p,q)‖ ≤ D/t * Real.exp (-β*(dist p q/w))) :
    ‖physicalHeatSmoothedKernel hr ((refSum t a 0:ℂ) • (M-U)) (p,q)‖ ≤
      2*(C+D)/t^2 * Real.exp (-min α β*(dist p q/w)) := by
  let L : Op →L[ℂ] ℂ := (innerSL ℂ (physicalHeatVector hr p)).comp
    (ContinuousLinearMap.apply ℂ E₀ (physicalHeatVector hr q))
  change ‖L ((refSum t a 0:ℂ) • (M-U))‖ ≤ _
  obtain ⟨hp,hp'⟩ := shape_zero ht hu ha
  have hh : refSum t a 0 ≤ 2/t := (le_div_iff₀ ht).mpr (by rwa [mul_comm])
  rw [map_smul,map_sub,norm_smul,Complex.norm_real,Real.norm_of_nonneg hp.le]
  refine (mul_le_mul hh (norm_sub_le _ _) (norm_nonneg _) (by positivity)).trans ?_
  have he {x y : ℝ} (h : x ≤ y) :
      Real.exp (-y*(dist p q/w)) ≤ Real.exp (-x*(dist p q/w)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (by positivity))
  have hm := h₁.trans (mul_le_mul_of_nonneg_left (he (min_le_left α β)) (by positivity))
  have hn := h₂.trans (mul_le_mul_of_nonneg_left (he (min_le_right α β)) (by positivity))
  refine (mul_le_mul_of_nonneg_left (add_le_add hm hn) (by positivity : 0 ≤ 2/t)).trans_eq ?_
  ring

theorem switched_cap (hd : 0 < δ) (hb : 0 ≤ B) :
    ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ {w t : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      w^2 = t → ∀ {Ω : Type} [MeasurableSpace Ω] {G₀ : KineticMatrix}
      (hG : matrixCube G₀ (1/8)) {d : Modes.Sample (ℕ → Ω)} {a x : Coordinates.Kinetic}
      (z : ℕ → Ω) (hr : 0 < t/512) (hx : ‖x‖ ≤ 1/8),
      ‖x‖ ≤ 1/32 → d.ref.D = (matrixKinetic G₀ hG).D → Decay.Prepared (d.V z) w B →
      ∀ hs : Secure d t a (t/δ), ∀ p q : UnitTorus,
      ‖physicalHeatSmoothedKernel hr (switchedColumn d hs.positive hx hs.small z) (p,q)‖ ≤
        C/t^2 * Real.exp (-α*(dist p q/w)) := by
  obtain ⟨C,α,hc,hα,h⟩ := replay_rapid hd hb
  obtain ⟨D,β,hd',hβ,h'⟩ := short_rates Unit
  obtain ⟨U,u,hu,hu',hm⟩ := rapid_kernel hα
  obtain ⟨V,v,hv,hv',hn⟩ := rapid_kernel hβ
  refine ⟨2*(U*C+V*D),min u v,by positivity,lt_min hu' hv',?_⟩
  intro w t hw h₀ hπ ht Ω _ G₀ hG d a x z hr hx hs hD hV h₁ p q
  have hl : t ≤ 1 := ht ▸ pow_le_one₀ hw.le h₀ (n:=2)
  have he := h' hw h₀ hπ h₁.positive ht.ge
  exact difference_cap h₁.positive hl h₁.small hw (mul_nonneg hu hc) (mul_nonneg hv hd') hr
    (hm hw h₀ ht hr (h hw h₀ hπ ht.ge hG z hD (fun {_ _} hf => hV hf) h₁) hc p q)
    (hn hw h₀ ht hr (blank_rapid he hx hs h₁.small) hd' p q)

end Critical.LinearFlow.Meter
