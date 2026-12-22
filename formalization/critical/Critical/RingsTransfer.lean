import Critical.RingsRayleigh

/-! The second transition is constant once its Rayleigh argument is at
least six times the threshold. Compare the remaining part of that
criterion directly, without differentiating an infimum. -/
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance ringsTransferInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
local notation "ν₀" => (volume : Measure UnitTorus)
variable {r s t w k D C B n M : ℝ} {a : RealAxis.HeatSymbol} {z : UnitTorus}
    {G : KineticMatrix} {A : Hamiltonian} {V : UnitTorusOperator}

variable {δ ε H : ℝ} {S : Set UnitTorus} {A' : Hamiltonian}
open Screen

def values (a : RealAxis.HeatSymbol) (A : Hamiltonian) (t : ℝ) (S : Set UnitTorus) :=
  {y : ℝ | ∃ u, Supported u S ∧ 0 < Screen.mass u ∧
    y = t*level a (form A) t u/Screen.mass u}

def base (a : RealAxis.HeatSymbol) (A : Hamiltonian) (t δ : ℝ) (S : Set UnitTorus) :=
  min (rayleigh a (form A) t S) (6*δ)

private theorem bounded (S : Set UnitTorus) (ht : 0 < t) (h : Lower a (form A) t δ) :
    BddBelow (values a A t S) := by
  refine ⟨δ,?_⟩
  rintro _ ⟨u,_,hm,rfl⟩
  rw [le_div_iff₀ hm]
  exact (le_of_eq (by field_simp : δ * Screen.mass u = t*(δ/t*Screen.mass u))).trans
    (mul_le_mul_of_nonneg_left (h _) ht.le)

private theorem least (ht : 0 < t) (h : Lower a (form A) t δ) (u : UnitTorusDomain)
    (hu : Supported u S) :
    rayleigh a (form A) t S/t*Screen.mass u ≤ level a (form A) t u := by
  rcases (Screen.mass_nn u).eq_or_lt with h₁|h₁
  · have hh := h u
    rw [← h₁,mul_zero] at hh ⊢
    exact hh
  have hh : rayleigh a (form A) t S ≤ t*level a (form A) t u/Screen.mass u :=
    csInf_le (bounded S ht h) ⟨u,hu,h₁,rfl⟩
  rw [le_div_iff₀ h₁] at hh
  rw [div_mul_eq_mul_div,div_le_iff₀ ht,mul_comm _ t]
  exact hh

private theorem compare (ht : 0 < t) (h : Lower a (form A) t δ)
    (h' : Lower a (form A') t δ) (he : 0 < ε) (hH : 0 ≤ H)
    (hv : ∀ u : UnitTorusDomain, ∀ b : ℝ, 0 ≤ b → b ≤ ε → Low a A t δ b S u →
      level a (form A') t u - level a (form A) t u ≤ H*Screen.mass u) :
    base a A' t δ S - base a A t δ S ≤ t*H := by
  have hh := mul_nonneg ht.le hH
  by_cases hn : (values a A t S).Nonempty
  · rcases le_or_gt (6*δ) (rayleigh a (form A) t S) with h₁|h₁
    · rw [base,base,min_eq_right h₁]
      exact (sub_nonpos.mpr (min_le_right _ _)).trans hh
    refine le_of_forall_pos_le_add fun b hb => ?_
    have hpos := lt_min hb he
    obtain ⟨_,⟨u,hu,hm,rfl⟩,hi⟩ := exists_lt_of_csInf_lt hn
      (show sInf (values a A t S) < rayleigh a (form A) t S + min b ε from
        lt_add_of_pos_right _ hpos)
    have hlow : Low a A t δ (min b ε) S u := by
      refine ⟨hu,rayleigh a (form A) t S/t,div_le_div_of_nonneg_right h₁.le ht.le,
        least ht h,?_⟩
      rw [← add_div,div_mul_eq_mul_div,le_div_iff₀ ht,mul_comm _ t]
      exact ((div_lt_iff₀ hm).mp hi).le
    have hc := hv u _ hpos.le (min_le_right b ε) hlow
    have hu' : base a A' t δ S ≤ t*level a (form A') t u/Screen.mass u :=
      (min_le_left _ _).trans (csInf_le (bounded S ht h') ⟨u,hu,hm,rfl⟩)
    have he' : t*level a (form A') t u/Screen.mass u -
        t*level a (form A) t u/Screen.mass u ≤ t*H := by
      rw [← sub_div,← mul_sub,div_le_iff₀ hm,mul_assoc]
      exact mul_le_mul_of_nonneg_left hc ht.le
    rw [show base a A t δ S = rayleigh a (form A) t S from min_eq_left h₁.le]
    linarith only [hu',hi,he',min_le_left b ε]
  have hz (T : Hamiltonian) : rayleigh a (form T) t S = sInf (∅ : Set ℝ) := by
    refine congrArg sInf (show values a T t S = ∅ from Set.not_nonempty_iff_eq_empty.mp ?_)
    rintro ⟨_,u,hu,hm,rfl⟩
    exact hn ⟨_,u,hu,hm,rfl⟩
  rw [base,base,hz,hz,sub_self]
  exact hh

theorem base_diff (ht : 0 < t) (h : Lower a (form A) t δ)
    (h' : Lower a (form A') t δ) (he : 0 < ε) (hH : 0 ≤ H)
    (hv : ∀ u : UnitTorusDomain, ∀ b : ℝ, 0 ≤ b → b ≤ ε →
      Low a A t δ b S u ∨ Low a A' t δ b S u →
      |form A' u - form A u| ≤ H*Screen.mass u) :
    |base a A' t δ S - base a A t δ S| ≤ t*H := by
  refine abs_sub_le_iff.mpr ⟨compare ht h h' he hH ?_,compare ht h' h he hH ?_⟩
  · intro u b hb he' hu
    rw [level,level,add_sub_add_right_eq_sub]
    exact (le_abs_self _).trans (hv u b hb he' (Or.inl hu))
  intro u b hb he' hu
  rw [level,level,add_sub_add_right_eq_sub]
  exact (abs_sub_le_iff.mp (hv u b hb he' (Or.inr hu))).2

theorem clipped (a : RealAxis.HeatSymbol) (A : Hamiltonian) (t : ℝ) (hδ : 0 < δ)
    (S : Set UnitTorus) (H x : ℝ) :
    decision H δ x (rayleigh a (form A) t S) = decision H δ x (base a A t δ S) := by
  rw [base]
  rcases le_total (rayleigh a (form A) t S) (6*δ) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,decision,decision,second_off hδ h,second_off hδ le_rfl]

end Critical.Shield.Rings
