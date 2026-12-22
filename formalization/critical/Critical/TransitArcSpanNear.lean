import Critical.TransitArcSpanRows

noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Shield Shield.Alarm
open Shield.Alarm.OffBall.Collar Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {Ω : Type*} [MeasurableSpace Ω] {δ w B : ℝ} {G : KineticMatrix}


theorem span_near (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C M b : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ 0 < b ∧
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ (hr' : 0 < w^2/512) {G : KineticMatrix} (hG : matrixCube G (1/8))
        (y : Contact Ω δ), y.a = matrixHeat G hG → y.S = w^2 →
      ∀ ω ν : Ω, Prepared (y.b.V ω) w B → Prepared (y.b.V ν) w B →
      ∀ {x z : UnitTorus} {R ε : ℝ}, dist x z ≤ R/256 → 0 ≤ ε →
      FormError (y.b.A ω) (y.b.A ν) (w^2) ε (testing (R/4) x) →
      w^2*‖physicalHeatSmoothedKernel hr' (y.G ω) (x,z) -
        physicalHeatSmoothedKernel hr' (y.G ν) (x,z)‖ ≤ C*Real.exp (-(b*(R/w))) + M*ε := by
  obtain ⟨κ,hκ,hl⟩ := matrix_localize hd hB
  obtain ⟨C,γ,hC,hγ,hc⟩ := span_rows
  refine ⟨4*readingCost δ C κ,16*C^2/δ^2,min κ γ/256,
    by unfold readingCost; positivity,by positivity,by positivity,?_⟩
  intro w hw hu hπ hr' G hG y ha ht ω ν hp hq x z R ε hz he hf
  let p := y.medium hG ω ha ht
  let q := y.medium hG ν ha ht
  have hr : R/w/256*w = R/256 := by field_simp; ring
  have hv : testing (48*(R/w/256*w)) x ⊆ testing (R/4) x := by
    intro t h
    change dist t x ≤ 48*(R/w/256*w) at h
    rw [hr] at h
    change dist t x ≤ R/4
    linarith only [h,hz,dist_nonneg (x := x) (y := z)]
  have heq (ξ : Ω) : ham (y.medium hG ξ ha ht) = y.b.A ξ := y.principal_eq hG ha ξ
  have hh : FormError (ham p) (ham q) (w^2) ε (testing (48*(R/w/256*w)) x) := by
    rw [heq ω,heq ν]
    exact fun f h => hf f (h.mono fun _ h' h₀ => h' (fun h₁ => h₀ (hv h₁)))
  have ht' := close_response hw hu hd hκ hγ he p q (hl hw hu hπ hG p hp)
    (hl hw hu hπ hG q hq) hh (hc hw hu hr') (hz.trans_eq hr.symm)
  rw [← span_vector_pair hr' hw, show min κ γ/256*(R/w) = min κ γ*(R/w/256) by ring]
  exact ht'

end Critical.Trajectory.FirstContact.Contact
