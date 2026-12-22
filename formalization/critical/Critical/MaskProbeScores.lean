import Critical.MaskProbeFamily
import Critical.MaskScores

/-! The finite signed-permutation list used in the smooth score. The
normalizer for each test is computed in Euclidean space once and for all. -/

noncomputable section
namespace Critical.Shield.Pulse
open PAM4D FixedMass MeasureTheory Filter
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

namespace Axes

theorem compose_back (s r : Axes) : (s.compose r).compose r.back = s := by
  apply Prod.ext
  · ext i
    simp [compose,back]
  · funext i
    simp only [compose,back,Equiv.trans_apply,Equiv.symm_apply_apply]
    cases s.2 i <;> cases r.2 (s.1 i) <;> rfl

theorem back_compose (s r : Axes) : (s.compose r.back).compose r = s := by
  apply Prod.ext
  · ext i
    simp [compose,back]
  · funext i
    simp only [compose,back,Equiv.trans_apply]
    cases s.2 i <;> cases r.2 (r.1.symm (s.1 i)) <;> rfl

def reorder (r : Axes) : Equiv.Perm Axes where
  toFun s := s.compose r
  invFun s := s.compose r.back
  left_inv s := s.compose_back r
  right_inv s := s.back_compose r

end Axes

def reindex (m : ℕ) (s : Axes) : Equiv.Perm (Fin (size m)) :=
  let e := Fintype.equivFin (Fin m × Axes)
  e.symm.trans ((Equiv.prodCongr (Equiv.refl (Fin m)) s.reorder).trans e)

variable {m : ℕ} (P : Fin m → Pulse)

theorem orbit_reindex (s : Axes) (j : Fin (size m)) :
    orbit P (reindex m s j) = (orbit P j).permute s := by
  simp only [orbit,reindex,Equiv.trans_apply,Equiv.symm_apply_apply,
    Equiv.prodCongr_apply,Equiv.refl_apply,permute_twice]
  rfl

theorem orbit_sum (s : Axes) (f : UnitTorusL2 → ℝ) (w : ℝ) (y : UnitTorus) :
    (∑ j, f (s.pull ((orbit P j).fixed w (s.act y)))) =
      ∑ j, f ((orbit P j).fixed w y) := by
  simpa only [orbit_reindex,permute_fixed] using Equiv.sum_comp (reindex m s)
    (fun j => f ((orbit P j).fixed w y))

theorem orbit_score (s : Axes) (f : UnitTorusL2 → ℝ) (w : ℝ) (y : UnitTorus) :
    score (fun j => f (s.pull ((orbit P j).fixed w (s.act y)))) =
      score (fun j => f ((orbit P j).fixed w y)) := by
  unfold score total
  rw [orbit_sum P s (fun a => Real.exp (sharp (size m) * f a))]

variable [NeZero m]

theorem size_pos (m : ℕ) [NeZero m] : 0 < size m := Fintype.card_pos

def probes (w : ℝ) : Probes where
  m := size m
  nonempty := ⟨(size_pos m).ne'⟩
  p j := (orbit P j).fixed w
  measurable j := (orbit P j).fixed_measurable w

theorem probes_real (w : ℝ) (j : Fin (probes P w).m) (y : UnitTorus) :
    ∀ᵐ x ∂volume, ((probes P w).p j y x).im = 0 := (orbit P j).fixed_real w y

theorem probes_translate (w : ℝ) (j : Fin (probes P w).m) (x y : UnitTorus) :
    (probes P w).p j (x+y) = torusTranslationIsometry y ((probes P w).p j x) :=
  (orbit P j).fixed_translate w x y

theorem probes_limit {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ j y, |‖(probes P w).p j y‖-1| < ε :=
  orbit_fixed_limit P hε

theorem probes_score (s : Axes) (f : UnitTorusL2 → ℝ) (w : ℝ) (y : UnitTorus) :
    score (fun j => f (s.pull ((probes P w).p j (s.act y)))) =
      score (fun j => f ((probes P w).p j y)) := orbit_score P s f w y

/-- Only the single-test change-of-variables identity is needed. The
finite normalized log-sum-exp is then exactly equivariant. -/
theorem probes_run {Z : Type} [MeasurableSpace Z] (b d : Modes.Sample Z)
    (a a' : RealAxis.HeatSymbol) (t R w : ℝ) (ω ω' : Z) (s : Axes) (y : UnitTorus)
    (h : ∀ u, Local.reading a (b.A ω) t (testing R y) (s.pull u) =
      Local.reading a' (d.A ω') t (testing R (s.act y)) u) :
    (probes P w).run b a t R ω y = (probes P w).run d a' t R ω' (s.act y) := by
  rw [Probes.run,Probes.run,← probes_score P s
    (Local.reading a (b.A ω) t (testing R y)) w y]
  simp only [h]

theorem probes_bound {Z : Type} [MeasurableSpace Z] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ (b : Modes.Sample Z) (a : RealAxis.HeatSymbol) (ω : Z)
      {t δ : ℝ}, 0 < t → 0 < δ → Screen.Lower a (Screen.form (b.A ω)) t δ →
      ∀ R y, (probes P w).run b a t R ω y ≤ (1+ε)^2/δ := by
  filter_upwards [probes_limit P hε] with w hw b a ω t δ ht hd hg R y
  apply score_upper
  intro i
  have hn : ‖(probes P w).p i y‖ ≤ 1+ε := by linarith [(abs_lt.mp (hw i y)).2]
  exact (Local.range (testing R y) ((probes P w).p i y) ht hd hg).2.trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn 2) hd.le)

end Critical.Shield.Pulse
