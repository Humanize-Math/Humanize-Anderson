import Critical.TangentThermalProfiles

/-! Compact approximation in all concentric balls yields a uniform
exponential moment in the smooth distance. -/
noncomputable section
namespace Critical.Shield.Alarm.Thermal
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout Decay
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 650000

local notation "H" => UnitTorusL2
local notation "ν" => (volume : Measure UnitTorus)
variable {s w r κ γ η C D : ℝ} {x y : UnitTorus} {u v : H}

private theorem weight_inside (hw : 0 < w) (hu : w ≤ 1) (hk : 0 ≤ κ) {R : ℝ} (hR : 0 ≤ R)
    (h : Inside u x (R*w)) :
    ‖Decay.weight (screeningDistanceWeight x w κ) u‖ ≤ Real.exp (κ*(1+8*R))*‖u‖ := by
  refine norm_exponentialWeight_source_le _ ?_ u h
  intro z hz
  have hh : dist z x ≤ R*w := hz
  have hl := (screeningDistanceWeight_bounds x z hw hu hk).2
  have he : screeningDistanceWeight x w κ z ≤ κ*(1+2*Real.pi*R) := by
    refine (hl.trans (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*Real.pi)) w)
      (by positivity : 0 ≤ κ/w))).trans_eq ?_
    field_simp
    ring
  refine he.trans (mul_le_mul_of_nonneg_left ?_ hk)
  linarith only [mul_le_mul_of_nonneg_right Real.pi_le_four hR]

def factor (κ γ : ℝ) : ℝ := Real.exp κ+2*Real.exp (9*κ)/(1-Real.exp (8*κ-γ))

theorem factor_pos (hg : 8*κ < γ) : 0 < factor κ γ := by
  have hh : 0 < 1-Real.exp (8*κ-γ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (sub_neg.mpr hg))
  unfold factor
  positivity

theorem Profile.weighted (h : Profile u x w C γ) (hw : 0 < w) (hu : w ≤ 1)
    (hk : 0 ≤ κ) (hg : 8*κ < γ) :
    ‖Decay.weight (screeningDistanceWeight x w κ) u‖ ≤ factor κ γ*C := by
  let ψ := Decay.weight (screeningDistanceWeight x w κ)
  let b := Real.exp (8*κ-γ)
  let T := 2*Real.exp (9*κ)/(1-b)
  have hb : 0 < 1-b := sub_pos.mpr (Real.exp_lt_one_iff.mpr (sub_neg.mpr hg))
  have hbp : 0 < b := Real.exp_pos _
  have hT : 0 ≤ T := by unfold T; positivity
  have hc := h.nn
  have hγ : 0 ≤ γ := by linarith
  have hs (n : ℕ) (g : H) (hi : Inside g x (n*w)) (hn : ‖g‖ ≤ C)
      (he : ‖u-g‖ ≤ C*Real.exp (-(γ*n))) :
      ‖ψ g‖ ≤ (Real.exp κ+T*(1-b^n))*C := by
    induction n generalizing g with
    | zero =>
      have hh := weight_inside hw hu hk (by simp : (0:ℝ) ≤ ↑(0:ℕ)) hi
      simpa using hh.trans (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le)
    | succ n ih =>
      obtain ⟨f,hf,hf',he'⟩ := h.approx n (Nat.cast_nonneg _)
      have hd : Inside (g-f) x ((↑(n+1:ℕ):ℝ)*w) := by
        filter_upwards [hi,hf,Lp.coeFn_sub g f] with z hz hz' hd hm
        have hn : z ∉ testing (n*w) x := by
          intro h'
          exact hm (le_trans (show dist z x ≤ n*w from h')
            (mul_le_mul_of_nonneg_right (by push_cast; linarith) hw.le))
        rw [hd,Pi.sub_apply,hz hm,hz' hn,sub_zero]
      have hd' := weight_inside hw hu hk (Nat.cast_nonneg _) hd
      have hh : ‖g-f‖ ≤ 2*(C*Real.exp (-(γ*n))) := by
        rw [two_mul]
        have hv : Real.exp (-(γ*↑(n+1:ℕ))) ≤ Real.exp (-(γ*n)) :=
          Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
            (by push_cast; linarith) hγ))
        exact (norm_sub_le_norm_sub_add_norm_sub g u f).trans (add_le_add
          ((norm_sub_rev _ _).le.trans (he.trans (mul_le_mul_of_nonneg_left hv hc))) he')
      have hp := hd'.trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
      rw [show ψ g = ψ f + ψ (g-f) by rw [map_sub]; abel]
      refine (norm_add_le _ _).trans ((add_le_add (ih f hf (hf'.trans h.size) he') hp).trans_eq ?_)
      have hmul : Real.exp (κ*(1+8*↑(n+1:ℕ)))*Real.exp (-(γ*n)) = Real.exp (9*κ)*b^n := by
        unfold b
        rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
        push_cast
        ring_nf
      have ht : T*(1-b) = 2*Real.exp (9*κ) := div_mul_cancel₀ _ hb.ne'
      rw [pow_succ]
      linear_combination 2*C*hmul - C*b^n*ht
  obtain ⟨n,hn⟩ := exists_nat_ge (Metric.diam (Set.univ : Set UnitTorus)/w)
  have hi : Inside u x (n*w) := by
    filter_upwards with z
    intro hz
    exact (hz ((Metric.dist_le_diam_of_mem isCompact_univ.isBounded
      (Set.mem_univ z) (Set.mem_univ x)).trans ((div_le_iff₀ hw).mp hn))).elim
  refine (hs n u hi h.size (by rw [sub_self,norm_zero]; positivity)).trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add_left
    (mul_le_of_le_one_right hT (sub_le_self 1 (pow_nonneg hbp.le n))) _) hc

end Critical.Shield.Alarm.Thermal
