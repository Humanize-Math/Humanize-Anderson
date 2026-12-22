import Critical.MaskResponse

/-! A bounded extension of each compressed inverse reading. The same
supported test family works even when earlier masks have failed to
produce a gap. On any scalar Lipschitz path the global operator-norm
estimate below gives the weak derivative bound required for the score. -/
noncomputable section
namespace Critical.Shield.Local
open FixedMass PAM4D MeasureTheory Filter Readout
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable (a : RealAxis.HeatSymbol) (A : Hamiltonian) (t δ : ℝ)
  (S : Set UnitTorus) (p : UnitTorusL2)

/-- The positive part of the trial is unchanged by restricting to this
ball whenever the lower bound is at least half the designated gap. -/
def radius : ℝ := 4*t*‖p‖/δ

def contract (r : ℝ) (u : UnitTorusDomain) : UnitTorusDomain :=
  ((r/max 1 ‖(u:UnitTorusL2)‖:ℝ):ℂ) • u

def capped (u : UnitTorusDomain) : ℝ :=
  min (2*‖p‖^2/δ) (max (trial a A t p (contract (radius t δ p) u)/t) 0)

def points : Set ℝ := {x | ∃ u, Screen.Supported u S ∧ x = capped a A t δ p u}

def extended := sSup (points a A t δ S p)

theorem points_nonempty : (points a A t δ S p).Nonempty := by
  obtain ⟨u,hu,_⟩ := zero a A t S p
  exact ⟨_,u,hu,rfl⟩

theorem points_bounded : BddAbove (points a A t δ S p) := by
  refine ⟨2*‖p‖^2/δ,?_⟩
  rintro _ ⟨u,_,rfl⟩
  exact min_le_left _ _

theorem capped_le {u : UnitTorusDomain} (hu : Screen.Supported u S) :
    capped a A t δ p u ≤ extended a A t δ S p :=
  le_csSup (points_bounded _ _ _ _ _ _) ⟨u,hu,rfl⟩

theorem contract_norm {r : ℝ} (hr : 0 ≤ r) (u : UnitTorusDomain) :
    ‖(contract r u : UnitTorusL2)‖ ≤ r := by
  have hm : 0 < max 1 ‖(u:UnitTorusL2)‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [contract,Submodule.coe_smul_of_tower,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hr hm.le),div_mul_eq_mul_div,div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr

theorem contract_onto {r : ℝ} {S : Set UnitTorus} {u : UnitTorusDomain}
    (hu : Screen.Supported u S) (hr : ‖(u:UnitTorusL2)‖ < r) :
    ∃ v, Screen.Supported v S ∧ contract r v = u := by
  have hp := (norm_nonneg _).trans_lt hr
  let c := ((r:ℂ))⁻¹
  have hc : ‖((c • u:UnitTorusDomain):UnitTorusL2)‖ ≤ 1 := by
    rw [Submodule.coe_smul_of_tower,norm_smul,show c = (r:ℂ)⁻¹ from rfl,norm_inv,
      Complex.norm_real,Real.norm_of_nonneg hp.le,inv_mul_le_iff₀ hp,mul_one]
    exact hr.le
  refine ⟨c • u,supported_smul hu c,?_⟩
  rw [contract,max_eq_left hc,div_one]
  exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne') _

variable {a A t δ}

theorem extended_range (a : RealAxis.HeatSymbol) (A : Hamiltonian)
    (t : ℝ) (hd : 0 < δ) :
    extended a A t δ S p ∈ Set.Icc (0:ℝ) (2*‖p‖^2/δ) := by
  obtain ⟨u,hu,_⟩ := zero a A t S p
  refine ⟨le_trans (le_min (by positivity) (le_max_right _ _)) (capped_le _ _ _ _ S p hu),
    csSup_le (points_nonempty _ _ _ _ _ _) ?_⟩
  rintro _ ⟨_,_,rfl⟩
  exact min_le_left _ _

theorem norm_lt (ht : 0 < t) (hd : 0 < δ)
    (hg : Screen.Lower a (Screen.form A) t (δ/2)) {u : UnitTorusDomain}
    (hu : 0 < trial a A t p u) : ‖(u:UnitTorusL2)‖ < radius t δ p := by
  have hh := hg u
  have hi := (Complex.re_le_norm ⟪p,(u:UnitTorusL2)⟫_ℂ).trans
    (norm_inner_le_norm p (u:UnitTorusL2))
  unfold Screen.mass at hh
  unfold trial at hu
  have he : δ/2/t * ‖(u:UnitTorusL2)‖ < 2*‖p‖ := by
    apply lt_of_mul_lt_mul_right _ (norm_nonneg (u:UnitTorusL2))
    linarith only [hu,hh,hi]
  rw [div_mul_eq_mul_div,div_lt_iff₀ ht] at he
  rw [radius,lt_div_iff₀ hd]
  linarith only [he]

theorem extended_eq (ht : 0 < t) (hd : 0 < δ)
    (hg : Screen.Lower a (Screen.form A) t (δ/2)) :
    extended a A t δ S p = reading a A t S p := by
  have hr := range S p ht (half_pos hd) hg
  refine le_antisymm (csSup_le (points_nonempty _ _ _ _ _ _) ?_) ?_
  · rintro _ ⟨u,hu,rfl⟩
    refine le_trans (min_le_right _ _) (max_le ?_ hr.1)
    exact div_le_div_of_nonneg_right
      (test S p ht (half_pos hd) hg (supported_smul hu _)) ht.le
  · rw [reading,div_le_iff₀ ht]
    apply csSup_le ⟨0,zero a A t S p⟩
    rintro _ ⟨u,hu,rfl⟩
    rcases le_or_gt (trial a A t p u) 0 with h|h
    · exact h.trans (mul_nonneg (extended_range S p a A t hd).1 ht.le)
    obtain ⟨v,hv,he⟩ := contract_onto hu (norm_lt p ht hd hg h)
    apply (div_le_iff₀ ht).mp
    apply le_trans _ (capped_le a A t δ S p hv)
    rw [capped,he]
    refine le_min ?_ (le_max_left _ _)
    exact (div_le_div_of_nonneg_right (test S p ht (half_pos hd) hg hu) ht.le).trans
      (hr.2.trans_eq (by ring))

private theorem capped_diff (a : RealAxis.HeatSymbol) (A : Hamiltonian)
    (ht : 0 < t) (hd : 0 < δ) (V : UnitTorusOperator) (u : UnitTorusDomain) :
    |capped a (shift A V) t δ p u - capped a A t δ p u| ≤
      (16*t*‖p‖^2/δ^2)*‖V‖ := by
  unfold capped
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_
    ((abs_max_sub_max_le_abs _ _ _).trans ?_))
  · rw [sub_self,abs_zero]; positivity
  rw [trial_shift,← sub_div,sub_right_comm,sub_self,zero_sub,abs_div,abs_neg,abs_of_pos ht]
  have hr : 0 ≤ radius t δ p := by unfold radius; positivity
  refine (div_le_div_of_nonneg_right ((quad_bound _ _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (contract_norm hr u) 2) (norm_nonneg _))) ht.le).trans_eq ?_
  unfold radius
  field_simp
  ring

theorem extended_lipschitz {a : RealAxis.HeatSymbol} {A : Hamiltonian}
    (ht : 0 < t) (hd : 0 < δ) (V : UnitTorusOperator) :
    |extended a (shift A V) t δ S p - extended a A t δ S p| ≤
      (16*t*‖p‖^2/δ^2)*‖V‖ := by
  apply abs_sub_le_iff.mpr
  constructor
  · apply sub_le_iff_le_add.mpr
    apply csSup_le (points_nonempty _ _ _ _ _ _)
    rintro _ ⟨u,hu,rfl⟩
    exact (sub_le_iff_le_add.mp (abs_sub_le_iff.mp
      (capped_diff p a A ht hd V u)).1).trans
        (add_le_add le_rfl (capped_le _ _ _ _ S p hu))
  · apply sub_le_iff_le_add.mpr
    apply csSup_le (points_nonempty _ _ _ _ _ _)
    rintro _ ⟨u,hu,rfl⟩
    exact (sub_le_iff_le_add.mp (abs_sub_le_iff.mp
      (capped_diff p a A ht hd V u)).2).trans
        (add_le_add le_rfl (capped_le _ _ _ _ S p hu))

end Critical.Shield.Local

