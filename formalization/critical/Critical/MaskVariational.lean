import Critical.MaskPartitionGeometry
import Critical.SeedPaint

/-! Quadratic readings of the Dirichlet compression. The variational
definition uses the current coefficients on the torus. It only restricts
the trial vectors and never recomputes earlier corrections. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

namespace Local
variable (a : RealAxis.HeatSymbol) (A : Hamiltonian) (t : ℝ)
  (S : Set UnitTorus) (p : UnitTorusL2)

def trial (u : UnitTorusDomain) :=
  2*(⟪p,(u:UnitTorusL2)⟫_ℂ).re - Screen.level a (Screen.form A) t u

def values : Set ℝ :=
  {z | ∃ u, Screen.Supported u S ∧ z = trial a A t p u}

def value := sSup (values a A t S p)

def reading := value a A t S p / t

theorem zero : (0:ℝ) ∈ values a A t S p := by
  refine ⟨0,?_,?_⟩
  · have he : ⇑(0 : UnitTorusL2) =ᵐ[(volume : Measure UnitTorus)] 0 :=
      Lp.coeFn_zero ℂ 2 volume
    exact he.mono (fun _ hz _ => hz)
  · simp [trial,Screen.level,Screen.form]

variable {a A t} {δ : ℝ}

theorem cost (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ)
    (u : UnitTorusDomain) : trial a A t p u ≤ ‖p‖^2 * t/δ := by
  have hh := hg u
  unfold Screen.mass at hh
  have hi := (Complex.re_le_norm ⟪p,(u:UnitTorusL2)⟫_ℂ).trans
    (norm_inner_le_norm p (u:UnitTorusL2))
  refine (sub_le_sub (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2)) hh).trans ?_
  field_simp
  rw [div_le_div_iff₀ ht hd]
  nlinarith only [sq_nonneg (δ*‖(u:UnitTorusL2)‖ - t*‖p‖)]

theorem bounded (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ) :
    BddAbove (values a A t S p) := by
  refine ⟨‖p‖^2 * t/δ,?_⟩
  rintro z ⟨u,_,rfl⟩
  exact cost p ht hd hg u

theorem range (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ) :
    reading a A t S p ∈ Set.Icc (0:ℝ) (‖p‖^2/δ) := by
  have h₀ := zero a A t S p
  refine ⟨div_nonneg (le_csSup (bounded S p ht hd hg) h₀) ht.le,(div_le_iff₀ ht).mpr ?_⟩
  rw [div_mul_eq_mul_div]
  refine csSup_le ⟨0,h₀⟩ ?_
  rintro z ⟨u,_,rfl⟩
  exact cost p ht hd hg u

theorem test (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ)
    {u : UnitTorusDomain} (hu : Screen.Supported u S) :
    trial a A t p u ≤ value a A t S p :=
  le_csSup (bounded S p ht hd hg) ⟨u,hu,rfl⟩

theorem monotone (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ)
    {T : Set UnitTorus} (h : S ⊆ T) :
    reading a A t S p ≤ reading a A t T p := by
  refine div_le_div_of_nonneg_right (csSup_le ⟨0,zero a A t S p⟩ ?_) ht.le
  rintro z ⟨u,hu,rfl⟩
  exact test T p ht hd hg (hu.mono fun _ hy hn => hy (fun hx => hn (h hx)))

end Local
end Critical.Shield
