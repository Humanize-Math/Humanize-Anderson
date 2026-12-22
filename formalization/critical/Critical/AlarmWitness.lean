import Critical.MaskSites
import Critical.MaskGap
import FixedMass.ScreeningComparisonGeometry

/-! The two ways in which the pre-insertion tests can fire.  A low
Rayleigh quotient is witnessed in the actual Dirichlet ball by a
unit vector.  In particular the infimum is not the empty infimum. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed
open scoped FixedMass ComplexConjugate InnerProductSpace ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

variable {a : RealAxis.HeatSymbol} {A : Hamiltonian} {t δ : ℝ}

theorem supported_positive (x : UnitTorus) {w : ℝ} (hw : 0 < w) :
    ∃ u : UnitTorusDomain, Screen.Supported u (testing w x) ∧ 0 < Screen.mass u := by
  obtain ⟨_,_,hCut⟩ := exists_screeningComparisonCutoffs
  obtain ⟨χ⟩ := hCut x hw (le_refl w)
  let F := χ.cutoff
  let u : UnitTorusDomain := ⟨torusInitialDataL2 F,unitSmooth_mem_domain F χ.cutoff_smooth⟩
  have he : ⇑(u:UnitTorusL2) =ᵐ[(volume : Measure UnitTorus)] F :=
    ContinuousMap.coeFn_toLp ..
  refine ⟨u,he.mono (fun y hy hy' => hy.trans (χ.cutoff_zero y hy')),?_⟩
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro hz
  rw [hz] at he
  have he' := he.symm.trans (Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus))
  have hs : (F : UnitTorus → ℂ) = 0 :=
    (Continuous.ae_eq_iff_eq (volume : Measure UnitTorus) F.continuous continuous_const).1 he'
  have hone : F x = 1 :=
    χ.cutoff_one x (Metric.mem_closedBall_self (show 0 ≤ w/(8*Real.pi) by positivity))
  exact one_ne_zero (hone.symm.trans (congrFun hs x))

structure Low (a : RealAxis.HeatSymbol) (A : Hamiltonian) (t δ : ℝ) (S : Set UnitTorus) where
  u : UnitTorusDomain
  support : Screen.Supported u S
  unit : ‖(u:UnitTorusL2)‖ = 1
  energy : t * Screen.level a (Screen.form A) t u ≤ 6*δ

theorem level_eq (a : RealAxis.HeatSymbol) (A : Hamiltonian) (t : ℝ) (u : UnitTorusDomain) :
    Screen.level a (Screen.form A) t u = (⟪Local.op a A t u,(u:UnitTorusL2)⟫_ℂ).re := by
  rw [Local.op_apply,inner_add_left,Complex.add_re]
  rfl

theorem low {w : ℝ} (hw : 0 < w) {y : UnitTorus}
    (h : Screen.rayleigh a (Screen.form A) t (testing w y) < 6*δ) :
    Nonempty (Low a A t δ (testing w y)) := by
  obtain ⟨v,hv,hv'⟩ := supported_positive y hw
  unfold Screen.rayleigh at h
  obtain ⟨_,⟨u,hu,hm,rfl⟩,he⟩ := exists_lt_of_csInf_lt
    (Set.nonempty_of_mem (show t * Screen.level a (Screen.form A) t v / Screen.mass v ∈
      {z : ℝ | ∃ f, Screen.Supported f (testing w y) ∧ 0 < Screen.mass f ∧
        z = t * Screen.level a (Screen.form A) t f / Screen.mass f}
      from ⟨v,hv,hv',rfl⟩)) h
  have hn : 0 < ‖(u:UnitTorusL2)‖ := (norm_nonneg _).lt_of_ne (by
    intro hz
    unfold Screen.mass at hm
    rw [← hz] at hm
    norm_num at hm)
  let c := ‖(u:UnitTorusL2)‖⁻¹
  refine ⟨⟨(c:ℂ) • u,Local.supported_smul hu _,?_,?_⟩⟩
  · rw [Submodule.coe_smul_of_tower,norm_smul,Complex.norm_real,Real.norm_of_nonneg
      (show 0 ≤ c from (inv_pos.mpr hn).le),inv_mul_cancel₀ hn.ne']
  · refine le_trans (le_of_eq ?_) he.le
    rw [level_eq,level_eq,Submodule.coe_smul_of_tower,map_smul,inner_smul_left,
      inner_smul_right,Complex.conj_ofReal,Complex.re_ofReal_mul,
      Complex.re_ofReal_mul,Screen.mass]
    unfold c
    field_simp
    exact Or.inl (sq _)

variable {Z : Type} [MeasurableSpace Z] {β N τ n : ℝ} {s : Setup β}
  {m : Method s} {r : Mesh s N τ} {b : Sample Z} {ω : Z} {j : ℕ} {z : UnitTorus}

theorem witness (h : m.alarm r a n j b z ω) :
    let t := r.t (j+1)
    let w := Real.sqrt t
    ∃ y, dist y z ≤ 2*w ∧
      ((∃ i, m.H < Local.reading a (b.A ω) t (testing (m.C*n*w) y) ((m.probes w).p i y)) ∨
       Nonempty (Low a (b.A ω) t (10*s.δ) (testing (m.width.B*w) y))) := by
  obtain ⟨y,hy,hs|hs⟩ := h
  · exact ⟨y,hy,Or.inl ((m.probes _).detect _ _ _ _ _ hs)⟩
  · exact ⟨y,hy,Or.inr (low (mul_pos (lt_of_lt_of_le (by norm_num) m.width.wide)
      (Real.sqrt_pos.mpr (r.pos _))) hs)⟩

end Critical.Shield.Alarm

