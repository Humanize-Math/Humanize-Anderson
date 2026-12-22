import Critical.SeedGrid
import Critical.SeedScale
import Critical.SeedBounds
import Critical.FieldInsertions

/-! A single list of squared radii serves the gap induction,
the local trace test and the total perturbation bound. In particular
the constants used at an endpoint are independent of its length. -/
noncomputable section
namespace Critical.Seed
open Filter Topology Modes Readout
set_option maxHeartbeats 480000

structure Setup (β : ℝ) where
  beta : 0 < β
  short : β ≤ 1
  δ : ℝ
  pos : 0 < δ
  small : 10*δ ≤ 1/8
  g : ℝ
  ratio : 0 < g
  step : g ≤ 10*δ/2
  M : ℝ
  amp : 24 ≤ M
  loss : Loss
  capacity : 1+6/Real.log (1+g) ≤ loss.K

variable {β : ℝ} (s : Setup β)

namespace Setup
def potential := 1/8 + 4*s.M/s.g + 4*s.M
def H := max 81 (GapCount.constant s.δ s.potential ScreenCount.traceConstant)
def C := max 160000 (FinalTrace.allowance β s.H)

theorem nonneg : 0 ≤ s.M := by linarith only [s.amp]
theorem bound : 0 ≤ s.potential := by
  have := s.nonneg
  have := s.ratio
  unfold potential
  positivity
theorem large : 160000 ≤ s.C := le_max_left _ _

def Good (N n : ℝ) : Prop :=
  s.loss.Ready β N ∧
  (0 < n ∧ 5120 ≤ (10*s.δ)*n^2 ∧ 8*(5*(10*s.δ)+40*(1/8)) ≤ n^2) ∧
  16*(1/n^2+4*Real.exp (-(n^2)/3200))^2 ≤ 10*s.δ

theorem good : ∃ T : ℝ, ∀ N ≥ T, ∀ i : Cutoff, N ≤ i.length → s.Good N ⌊i.length⌋₊ := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 (s.loss.ready s.beta)
  obtain ⟨B,hB⟩ := eventually_atTop.1 (large_eventually s.pos)
  refine ⟨max A (B+1),fun N hN i hi =>
    ⟨hA N ((le_max_left _ _).trans hN),hB _ ?_⟩⟩
  linarith only [Nat.lt_floor_add_one i.length,hi,(le_max_right _ _).trans hN]
end Setup

structure Mesh (s : Setup β) (N τ : ℝ) where
  k : ℕ
  t : ℕ → ℝ
  start : t 0 = τ
  stop : t k = Real.exp (-2*β*N)
  pos : ∀ j, 0 < t j
  unit : ∀ j ≤ k, t j ≤ 1
  step : ∀ j < k, t j ≤ t (j+1) ∧ t (j+1) ≤ (1+s.g)*t j
  full : ∀ j, j+1 < k → (1+s.g)*t j = t (j+1)
  count : (k : ℝ) ≤ s.loss.K*N

variable {s : Setup β} {N τ L B : ℝ} {i : Cutoff}

theorem mesh (s : Setup β) (hl : 0 ≤ L) (hb : 0 < B) (hN : 8*(L+B+1)+2 ≤ N)
    (hn : N ≤ i.length) (hi : i.length ≤ 2*N) :
    Nonempty (Mesh s N (micro L B i)) := by
  have hu : 1 ≤ N := by linarith only [hl,hb,hN]
  obtain ⟨k,t,h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
    grid s.ratio (micro_pos hl hb i) s.beta hu (micro_bottom hl hb hN hi)
      (micro_top hl hb s.short (zero_le_one.trans hu) hn)
  exact ⟨⟨k,t,h₀,h₁,h₂,h₃,h₄,h₅,h₆.trans
    (mul_le_mul_of_nonneg_right s.capacity (zero_le_one.trans hu))⟩⟩

namespace Mesh
variable (r : Mesh s N τ)

theorem increasing {j l : ℕ} (hj : j ≤ l) (hl : l ≤ r.k) : r.t j ≤ r.t l := by
  induction hj with
  | refl => exact le_rfl
  | @step l h ih =>
    exact (ih (Nat.le_of_succ_le hl)).trans (r.step l hl).1

theorem first (j : ℕ) (hj : j ≤ r.k) : τ ≤ r.t j :=
  r.start.ge.trans (r.increasing (Nat.zero_le _) hj)

theorem last (j : ℕ) (hj : j ≤ r.k) : r.t j ≤ Real.exp (-2*β*N) :=
  (r.increasing hj le_rfl).trans r.stop.le

theorem drift (j : ℕ) (hj : j < r.k) :
    r.t j ≤ r.t (j+1) ∧ r.t (j+1) ≤ (1+10*s.δ/2)*r.t j :=
  ⟨(r.step j hj).1,(r.step j hj).2.trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl s.step) (r.pos j).le)⟩

end Mesh
end Critical.Seed
