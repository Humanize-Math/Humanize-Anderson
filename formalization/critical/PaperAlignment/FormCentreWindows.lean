import PaperAlignment.FormCentreLimits

/-! Choosing one covering array on a growing exhaustion of balls. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection.Centres
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Topology Set Classical
open scoped FixedMass NNReal InnerProductSpace
local instance centreExhaustFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

local notation "X₄" => Coordinates 4
variable {K : ℕ}

variable {A : ℕ → ℕ → Set X₄} {w : ℕ → ℕ → ℝ} {η : ℕ → ℝ}

def Covers (A : Set X₄) (r M : ℝ) (p : Fin K → X₄) :=
  ∀ x ∈ A, ‖x‖ ≤ M → ∃ i, dist x (p i) ≤ r

def Packed (A : ℕ → ℕ → Set X₄) (w : ℕ → ℕ → ℝ) (K : ℕ) :=
  ∀ d : ℕ, ∀ M : ℝ, 1 ≤ M → ∀ᶠ n in atTop,
    ∃ p : Fin K → X₄, Covers (A n d) (w n d) M p

theorem Packed.array (h : Packed A w K) :
    ∃ p : ℕ → ℕ → Fin K → X₄, ∀ d (M : ℝ), 1 ≤ M →
      ∀ᶠ n in atTop, Covers (A n d) (w n d) M (p n d) := by
  let good (n d l : ℕ) := ∃ p : Fin K → X₄, Covers (A n d) (w n d) l p
  let k (n d : ℕ) := Nat.findGreatest (good n d) n
  let p (n d : ℕ) := if hv : good n d (k n d) then hv.choose else (fun _ => 0)
  refine ⟨p,?_⟩
  intro d M hM
  have he : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  filter_upwards [h d ⌈M⌉₊ (hM.trans he),eventually_ge_atTop ⌈M⌉₊] with n hn hm
  have hk : good n d (k n d) := Nat.findGreatest_spec hm hn
  have hl : ⌈M⌉₊ ≤ k n d := Nat.le_findGreatest hm hn
  intro x hx h'
  rw [show p n d = hk.choose by unfold p; rw [dif_pos hk]]
  exact hk.choose_spec x hx (h'.trans (he.trans (Nat.cast_le.mpr hl)))

def Fixed (A : ℕ → ℕ → Set X₄) (η : ℕ → ℝ) (K : ℕ) :=
  ∃ c : ℕ → Fin K → X₄, ∀ d : ℕ, ∀ M : ℝ, 1 ≤ M →
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, Covers (A n d) (η d + ε) M (c d)

theorem Packed.fixed (h : Packed A w K) (hw : ∀ d, Tendsto (fun n => w n d) atTop (𝓝 (η d))) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Fixed (A ∘ ρ) η K := by
  obtain ⟨p,hp⟩ := h.array
  obtain ⟨ρ,c,hρ,hc⟩ := extract p
  refine ⟨ρ,hρ,c,?_⟩
  intro d M hM ε hε
  let r := η d + ε/2
  have hr : ∀ᶠ n in atTop, w (ρ n) d < r :=
    ((hw d).comp hρ.tendsto_atTop).eventually
      (gt_mem_nhds (show η d < r by unfold r; linarith))
  have hi (i : Fin K) : ∀ᶠ n in atTop,
      dist (p (ρ n) d i) (c d i) < ε/2 ∨ M+|r| < ‖p (ρ n) d i‖ := by
    rcases hc d i with h|h
    · exact (Metric.tendsto_nhds.mp h _ (half_pos hε)).mono fun _ hn => Or.inl hn
    · exact (h (M+|r|) (by linarith [abs_nonneg r])).mono fun _ hn => Or.inr hn
  filter_upwards [hρ.tendsto_atTop.eventually (hp d M hM),hr,eventually_all.mpr hi]
    with n hn hr' hn' x hx he
  obtain ⟨i,hi⟩ := hn x hx he
  refine ⟨i,?_⟩
  rcases hn' i with hy|hy
  · have hh := dist_triangle x (p (ρ n) d i) (c d i)
    unfold r at hr'
    linarith only [hh,hi,hy,hr']
  · have hh := dist_triangle (p (ρ n) d i) x 0
    rw [dist_zero_right,dist_zero_right,dist_comm] at hh
    linarith only [hh,hy,he,hr',hi,le_abs_self r]

end Critical.Shield.Alarm.Selection.Centres
