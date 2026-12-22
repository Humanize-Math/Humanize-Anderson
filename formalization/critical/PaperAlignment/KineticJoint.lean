import PaperAlignment.KineticWindowCoeff

/-! Joint approximation in the physical and transformed torus charts. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionTransferUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


namespace Transfer
abbrev Pair := UnitTorusL2 × UnitTorusL2
abbrev Action := Pair →L[ℝ] Pair
variable {B : KineticMatrix} (h : B.det ≠ 0) (w : ℕ → Window)


def put (n : ℕ) : H →L[ℝ] Pair :=
  ((w n).view.adjoint.comp (unitary h).symm.toContinuousLinearEquiv.toContinuousLinearMap).prod
    (w n).view.adjoint

theorem put_le (n : ℕ) (f : H) : ‖put h w n f‖ ≤ ‖f‖ := by
  rw [Prod.norm_def]
  exact max_le (((w n).lift_norm _).trans_eq ((unitary h).symm.norm_map f)) ((w n).lift_norm f)

def Tracked (x : ℕ → Pair) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ f : H, ∀ᶠ n in atTop, ‖x n - put h w n f‖ ≤ ε

theorem exact_track (f : H) : Tracked h w (fun n => put h w n f) := by
  intro ε he
  exact ⟨f,.of_forall fun _ => by simpa using he.le⟩

variable {h w} {x y : ℕ → Pair}

theorem Tracked.add (hx : Tracked h w x) (hy : Tracked h w y) :
    Tracked h w (fun n => x n + y n) := by
  intro ε he
  obtain ⟨u,hu⟩ := hx _ (half_pos he)
  obtain ⟨v,hv⟩ := hy _ (half_pos he)
  refine ⟨u+v,?_⟩
  filter_upwards [hu,hv] with n hu hv
  rw [map_add,add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add hu hv).trans_eq (add_halves ε))

theorem Tracked.smul (hx : Tracked h w x) (c : ℝ) :
    Tracked h w (fun n => c • x n) := by
  intro ε he
  have hc : 0 < ‖c‖+1 := by positivity
  obtain ⟨u,hu⟩ := hx _ (div_pos he hc)
  refine ⟨c • u,?_⟩
  filter_upwards [hu] with n hn
  rw [map_smul,← smul_sub,norm_smul]
  exact (mul_le_mul_of_nonneg_right (show ‖c‖ ≤ ‖c‖+1 by linarith) (norm_nonneg _)).trans
    ((le_div_iff₀' hc).mp hn)

theorem tracked_limit (x : ℕ → Pair)
    (hx : ∀ ε : ℝ, 0 < ε → ∃ y, Tracked h w y ∧
      ∀ᶠ n in atTop, ‖x n - y n‖ ≤ ε) : Tracked h w x := by
  intro ε he
  obtain ⟨y,hy,hd⟩ := hx _ (half_pos he)
  obtain ⟨f,hf⟩ := hy _ (half_pos he)
  refine ⟨f,?_⟩
  filter_upwards [hd,hf] with n hn hm
  rw [← dist_eq_norm] at hn hm ⊢
  exact (dist_triangle _ (y n) _).trans ((add_le_add hn hm).trans_eq (add_halves ε))

def Preserves (h : B.det ≠ 0) (w : ℕ → Window) (A : ℕ → Action) :=
  ∀ x, Tracked h w x → Tracked h w (fun n => A n (x n))

end Transfer
end Critical.Modes.Anisotropic
