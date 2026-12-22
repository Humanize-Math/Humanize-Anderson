import Critical.MaskResponseExtend
import Critical.MaskRayleighEnergy

/-! The bounded extension is jointly measurable in the random operator
and translated support, including on histories without a lower bound. -/
noncomputable section
namespace Critical.Shield.Local
open FixedMass PAM4D MeasureTheory Modes
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

private def capScalar (t δ : ℝ) (z : ℝ × ℝ × ℝ × ℝ) :=
  let c := (4*t*z.1/δ)/max 1 z.2.1
  min (2*z.1^2/δ)
    (max ((c^2*(2*z.2.2.1-z.2.2.2)+2*c*(1-c)*z.2.2.1)/t) 0)

private theorem capScalar_continuous (t δ : ℝ) : Continuous (capScalar t δ) := by
  have hc : Continuous (fun z : ℝ × ℝ × ℝ × ℝ => (4*t*z.1/δ)/max 1 z.2.1) :=
    ((continuous_const.mul continuous_fst).div_const δ).div
      (continuous_const.max continuous_snd.fst)
      (fun z => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne')
  exact ((continuous_const.mul (continuous_fst.pow 2)).div_const δ).min
    (((((hc.pow 2).mul ((continuous_const.mul continuous_snd.snd.fst).sub continuous_snd.snd.snd)).add
      (((continuous_const.mul hc).mul (continuous_const.sub hc)).mul continuous_snd.snd.fst)).div_const
        t).max continuous_const)

private theorem capped_eq (a : RealAxis.HeatSymbol) (A : Readout.Hamiltonian) (t δ : ℝ)
    (p : UnitTorusL2) (u : UnitTorusDomain) :
    capped a A t δ p u = capScalar t δ (‖p‖,‖(u:UnitTorusL2)‖,(⟪p,(u:UnitTorusL2)⟫_ℂ).re,
      Screen.level a (Screen.form A) t u) := by
  rw [capped,contract,trial_scale]
  rfl

theorem extended_measurable {Z : Type} [MeasurableSpace Z] (b : Sample Z)
    (a : RealAxis.HeatSymbol) (t δ w : ℝ)
    (p : UnitTorus → UnitTorusL2) (hp : Measurable p) :
    Measurable (fun z : Z × UnitTorus =>
      extended a (b.A z.1) t δ (testing w z.2) (p z.2)) := by
  let P := fun _ : ℝ => True
  haveI : Nonempty (Graph.Test w P) := by
    obtain ⟨u,hu,-⟩ := zero a 0 t (testing w 0) 0
    exact (Graph.exists_trial (P := P) hu trivial).nonempty
  obtain ⟨q,hq⟩ := Graph.dense w P
  let F (z : Z × UnitTorus) (f : Graph.Test w P) :=
    capped a (b.A z.1) t δ (p z.2) (Graph.trial z.2 f)
  have hc (z) : Continuous (F z) := by
    simp only [F,capped_eq]
    have hu := Graph.continuous_trial w P z.2
    exact (capScalar_continuous t δ).comp (continuous_const.prodMk
      (hu.norm.prodMk ((Complex.continuous_re.comp (continuous_const.inner hu)).prodMk
        (Graph.continuous_level b a t w P z.1 z.2))))
  have hm (j : ℕ) : Measurable (fun z => F z (q j)) := by
    letI := separableSpace_unitTorusL2
    have hpair : Continuous (fun z : UnitTorusL2 × UnitTorusL2 => (⟪z.1,z.2⟫_ℂ).re) :=
      Complex.continuous_re.comp (continuous_fst.inner continuous_snd)
    have hu : Measurable (fun z : Z × UnitTorus => (Graph.trial z.2 (q j) : UnitTorusL2)) :=
      (Graph.measurable_trial (q j)).comp measurable_snd
    simp only [F,capped_eq]
    exact (capScalar_continuous t δ).measurable.comp ((hp.comp measurable_snd).norm.prodMk
      (hu.norm.prodMk ((hpair.measurable.comp ((hp.comp measurable_snd).prodMk hu)).prodMk
        (Graph.measurable_level b a t (q j)))))
  have he (z : Z × UnitTorus) :
      extended a (b.A z.1) t δ (testing w z.2) (p z.2) = ⨆ j, F z (q j) := by
    have hb : BddAbove (Set.range (fun j => F z (q j))) := by
      refine ⟨2*‖p z.2‖^2/δ,?_⟩
      rintro _ ⟨j,rfl⟩
      exact min_le_left _ _
    apply le_antisymm (csSup_le (points_nonempty _ _ _ _ _ _) ?_)
      (ciSup_le fun j => capped_le _ _ _ _ _ _ (Graph.supported z.2 (q j)))
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨f,rfl⟩ := Graph.exists_trial (P := P) hu trivial
    exact hq.induction_on (p := fun v => F z v ≤ ⨆ j, F z (q j)) f
      (isClosed_le (hc z) continuous_const) (fun j => le_ciSup hb j)
  simp_rw [he]
  exact Measurable.iSup hm

end Critical.Shield.Local

