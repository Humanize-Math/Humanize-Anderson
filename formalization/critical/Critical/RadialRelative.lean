import Critical.RadialDecision

/-! Stability of both mask tests under a relative form perturbation.
The Rayleigh comparison also covers an empty trial set. -/
noncomputable section
namespace Critical.Shield.VaryMatrix

open PAM4D FixedMass MeasureTheory Modes Readout Set Filter Topology Seed
open Alarm.Mass Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 450000


variable {a b : RealAxis.HeatSymbol} {A B : Hamiltonian} {t δ ε : ℝ}

def Above (a : RealAxis.HeatSymbol) (A : Hamiltonian)
    (b : RealAxis.HeatSymbol) (B : Hamiltonian) (t ε : ℝ) :=
  ∀ u, Screen.level a (Screen.form A) t u ≤ (1+ε)*Screen.level b (Screen.form B) t u

theorem Above.rayleigh (h : Above a A b B t ε)
    (ht : 0 < t) (he : 0 ≤ ε) (ha : Screen.Lower a (Screen.form A) t δ)
    (r : ℝ) (x : UnitTorus) :
    Screen.rayleigh a (Screen.form A) t (testing r x) ≤
      (1+ε)*Screen.rayleigh b (Screen.form B) t (testing r x) := by
  let F (d : RealAxis.HeatSymbol) (T : Hamiltonian) (p : Graph.Positive r) :=
    t * Screen.level d (Screen.form T) t (Graph.trial x p) / Screen.mass (Graph.trial x p)
  have bd : BddBelow (Set.range (F a A)) := by
    refine ⟨δ,Set.forall_mem_range.mpr fun p => ?_⟩
    have hp : 0 < Screen.mass (Graph.trial x p) := Graph.mass_test _ _
    apply (le_div_iff₀ hp).mpr
    exact le_trans (le_of_eq (by field_simp : δ * Screen.mass (Graph.trial x p) =
      t*(δ/t*Screen.mass (Graph.trial x p)))) (mul_le_mul_of_nonneg_left (ha _) ht.le)
  rw [Graph.rayleigh_eq,Graph.rayleigh_eq]
  change (⨅ p, F a A p) ≤ (1+ε)*(⨅ p, F b B p)
  by_cases hn : Nonempty (Graph.Positive r)
  · letI := hn
    have hε : 0 < 1+ε := by positivity
    rw [mul_comm,← div_le_iff₀ hε]
    apply le_ciInf
    intro p
    rw [div_le_iff₀ hε]
    refine (ciInf_le bd p).trans ?_
    unfold F
    rw [div_mul_eq_mul_div,mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((h _).trans_eq (mul_comm _ _)) ht.le) (show 0 < Screen.mass (Graph.trial x p) from Graph.mass_test _ _).le
  · letI : IsEmpty (Graph.Positive r) := not_nonempty_iff.mp hn
    simp [iInf,Set.range_eq_empty]

theorem Above.reading (h : Above a A b B t ε) (ht : 0 < t) (hd : 0 < δ)
    (he : 0 ≤ ε) (ha : Screen.Lower a (Screen.form A) t δ)
    (hb : Screen.Lower b (Screen.form B) t δ) (S : Set UnitTorus) (p : UnitTorusL2) :
    Local.reading b B t S p - Local.reading a A t S p ≤ ε*(‖p+p‖^2/δ) := by
  rw [Local.reading,Local.reading,← sub_div,div_le_iff₀ ht,sub_le_iff_le_add]
  have h₀ : 0 ≤ Local.value a A t S p :=
    le_csSup (Local.bounded S p ht hd ha) (Local.zero _ _ _ _ _)
  apply csSup_le ⟨0,Local.zero _ _ _ _ _⟩
  rintro z ⟨u,hu,rfl⟩
  rcases le_total (Local.trial b B t p u) 0 with hz|hz
  · exact hz.trans (add_nonneg (by positivity) h₀)
  have hi := Local.cost (p+p) ht hd hb u
  have hj := Local.test S p ht hd ha hu
  unfold Local.trial at hi hz hj ⊢
  rw [inner_add_left,Complex.add_re] at hi
  have hh : Screen.level b (Screen.form B) t u ≤ ‖p+p‖^2*t/δ :=
    by linarith only [hi,hz]
  rw [← div_mul_eq_mul_div] at hh
  linarith only [mul_le_mul_of_nonneg_left hh he,h u,hj]

private theorem two_sided {x y : ℝ} (he : 0 ≤ ε)
    (h : x ≤ (1+ε)*y) (g : y ≤ (1+ε)*x) : |x - y| ≤ ε*|y| := by
  rw [abs_sub_le_iff]
  have hh := mul_le_mul_of_nonneg_left (le_abs_self y) he
  refine ⟨by linarith only [h,hh],?_⟩
  rcases le_total y x with h'|h'
  · exact (sub_nonpos.mpr h').trans (by positivity)
  linarith only [g,hh,mul_le_mul_of_nonneg_left h' he]

theorem pair (h : Above a A b B t ε) (g : Above b B a A t ε)
    (ht : 0 < t) (hd : 0 < δ) (he : 0 ≤ ε) (ha : Screen.Lower a (Screen.form A) t δ)
    (hb : Screen.Lower b (Screen.form B) t δ) (r : ℝ) (x : UnitTorus) :
    |Screen.rayleigh a (Screen.form A) t (testing r x) -
      Screen.rayleigh b (Screen.form B) t (testing r x)| ≤
        ε*|Screen.rayleigh b (Screen.form B) t (testing r x)| ∧
    ∀ (S : Set UnitTorus) (p : UnitTorusL2),
      |Local.reading a A t S p - Local.reading b B t S p| ≤ ε*(‖p+p‖^2/δ) :=
  ⟨two_sided he (h.rayleigh ht he ha _ _) (g.rayleigh ht he hb _ _),
    fun S p => abs_sub_le_iff.mpr ⟨g.reading ht hd he hb ha S p,h.reading ht hd he ha hb S p⟩⟩

end Critical.Shield.VaryMatrix
