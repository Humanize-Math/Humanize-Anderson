import Critical.MaskProbe
import Critical.MaskGap

/-! A finite list of normalized real translates fixes the probes for
every radius, including the endpoint where the grid step may shorten. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
open scoped Topology

def pulse (φ : UnitTorusMollifier) : Pulse where
  p := φ.φ
  smooth := φ.smooth
  δ := φ.radius
  radius := φ.radius_nonneg
  support := φ.support
  nonzero := by
    by_contra! h
    have := φ.mass
    simp [h] at this
  γ := 1
  time := zero_lt_one

structure Bank where
  m : ℕ
  [nonempty : NeZero m]
  list : Fin m → Pulse

attribute [instance] Bank.nonempty

namespace Bank
variable (b : Bank)

def tests (w : ℝ) : Probes where
  m := b.m
  p i := (b.list i).probe w
  measurable i := (b.list i).measurable w

theorem unit :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ i : Fin b.m, ∀ y, ‖(b.tests w).p i y‖ = 1 :=
  eventually_all.mpr fun i => (b.list i).eventually_norm_one

theorem bound {Z : Type} [MeasurableSpace Z] (l : Sample Z)
    (a : RealAxis.HeatSymbol) (ω : Z) {t δ : ℝ} (ht : 0 < t) (hd : 0 < δ)
    (hg : Screen.Lower a (Screen.form (l.A ω)) t δ) (w R : ℝ) (y : UnitTorus) :
    (b.tests w).run l a t R ω y ≤ 1/δ := by
  apply score_upper
  intro i
  exact (Local.range (testing R y) ((b.list i).probe w y) ht hd hg).2.trans
    (div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) ((b.list i).norm_le w y)) hd.le)

def method {β : ℝ} {s : Setup β} (v : Control s) (d : Density)
    {C H : ℝ} (hC : 0 < C) (hH : 0 < H) : Method s :=
  ⟨v,d,b.tests,C,hC,H,hH⟩

end Bank

theorem methods {β : ℝ} (s : Setup β) (φ : UnitTorusMollifier) {C H : ℝ}
    (hC : 0 < C) (hH : 0 < H) : ∃ m : Method s, m.C = C ∧ m.H = H := by
  let b : Bank := { m := 1, list := fun _ => pulse φ }
  exact ⟨b.method (control s).some (Density.normalize φ) hC hH,rfl,rfl⟩

end Critical.Shield
