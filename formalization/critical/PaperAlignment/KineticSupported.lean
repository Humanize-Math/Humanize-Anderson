import Critical.AlarmOrigin
import PaperAlignment.KineticReframe

/-! Fixed support and the monotonicity of the actual impulses. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance boundedObservationUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000


open Modes.Anisotropic
variable {b : ℕ → Window} {e : EuclideanRealL2} {u : ℕ → UnitTorusDomain} {M : ℝ}

theorem supported_tight (hp : Tendsto (fun n => (b n).L) atTop atTop)
    (hu : ∀ n, ‖(u n:UnitTorusL2)‖ = 1)
    (hr : ∀ n, unitTorusL2Conjugation (u n) = u n)
    (hs : ∀ᶠ n in atTop, Screen.Supported (u n)
      (testing (Real.sqrt (b n).t*M) (b n).z))
    (hw : ∀ f, Tendsto (fun n => ⟪f,(b n).view (u n)⟫_ℝ) atTop (𝓝 ⟪f,e⟫_ℝ)) :
    Tight b (fun n => u n) e := by
  refine ⟨hp,⟨1,zero_le_one,fun n => ?_⟩,hr,hw,?_⟩
  · exact ((@chart_norm_eq (b n).z (b n).L ⟨(b n).lpos⟩ _ (hr n)).trans (hu n)).le
  intro ε hε
  refine ⟨M,?_⟩
  filter_upwards [hs] with n hn
  refine lt_of_le_of_lt ?_ (sq_pos_of_pos hε)
  apply @chart_bounded (b n).z (b n).L ⟨(b n).lpos⟩ (u n)
  rwa [Window.L,inv_inv]

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}

theorem actual_increase {p : Course (Space Ω) m} (h : p.Origin W φ L B)
    {k j : ℕ} (hk : k ≤ j) (hj : j ≤ p.r.k) (z : Space Ω) (v : UnitTorusDomain) :
    Screen.form ((p.pre k).A z) v ≤ Screen.form ((p.pre j).A z) v := by
  obtain ⟨_,i,c,_,G,hG,hn,r,fit,start,hp,hm,_,rfl⟩ := h
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  let a := matrixHeat G hG
  let f := (m.rule W r a ⌊i.length⌋₊).flow r hn d
  let run := f.run d z hp (start.clipped hm _ _) start.good
    (m.geometry W r hG hn d fit rfl (seed_commutes φ (Seed.copy W 0) B i c _) z)
  exact run.evolution.increase hk hj v

end Critical.Shield.Alarm.Selection
