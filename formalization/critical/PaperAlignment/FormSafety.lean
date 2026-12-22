import PaperAlignment.FormBill
import Critical.AlarmTestingExclusion

/-! Common exceptional sets for the actual squared spatial suprema.
The final estimates hold along any sample skipping this countable
family, including any subsequence chosen for other observables. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Rows
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
open Classical Scan Mass Mass.Force

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {L B σ : ℝ}
variable {v : ℕ → Visit (supply P) scope} {G c H b D A : ℝ} {hσ : 0 < σ}

def Geometric (v : ℕ → Visit (supply P) scope) (hσ : 0 < σ) (ω : ℕ → Space Ω) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ d u : ℕ, ∀ᶠ n in atTop,
    ∑ i ∈ cells (v n) d u, peak (v n) d hσ i (ω n)^2 ≤ 9*3^4+K*(1+4*(u:ℝ))^5

theorem protect (h : m.Profiles) (hl : Tendsto (length v) atTop atTop)
    (ho : ∀ n, (v n).p.Origin W φ L B) (hσ' : σ ≤ 1/16)
    (hc : 0 < c) (hs : Prices v hσ c) (hg : 0 ≤ rate G) :
    ∃ a : Faults v G, ∀ ρ ω, StrictMono ρ → a.Skips ρ ω → Geometric (v ∘ ρ) hσ ω := by
  obtain ⟨C,D,A,hC,hd,ha,hu,hp⟩ := crowded_price h hl ho hσ' hc hs hg
  let f (z : ℕ) := (Nat.unpair z).1
  let g (z : ℕ) := (Nat.unpair z).2
  let T (k : ℕ) := debit D A (rate G) c k
  let a : Faults v G := {
    bad z n := crowded (v n) hσ (T (g (g z))) (f z) (f (g z)) (g (g z))
    negligible z := ⟨rate G + 1,by linarith,hp _ _ _⟩ }
  let K := max (C^2) (9*(Real.exp 1)^2)
  have hk : 0 ≤ K := (sq_nonneg _).trans (le_max_left _ _)
  let F := limitPrice D A (rate G) c
  have hf : 0 ≤ F := by unfold F limitPrice; positivity
  refine ⟨a,?_⟩
  intro ρ ω hρ hω
  refine ⟨K*F,mul_nonneg hk hf,?_⟩
  intro d u
  have he (k : ℕ) : ∀ᶠ n in atTop, ω n ∉ crowded (v (ρ n)) hσ (T k) d u k := by
    simpa only [a,f,g,Nat.unpair_pair] using hω (Nat.pair d (Nat.pair u k))
  have he' : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (4*u+1),
      ω n ∉ crowded (v (ρ n)) hσ (T k) d u k :=
    (eventually_all_finset _).mpr (fun k _ => he k)
  filter_upwards [hρ.tendsto_atTop.eventually hu,he'] with n hn hn'
  refine window_series (C := C) (K := K) (B := F)
    (cells (v (ρ n)) d u) (fun i => peak (v (ρ n)) d hσ i (ω n))
    (fun i => peak_nonneg _ _ _ i _) (fun i => hn d i (ω n))
    (le_max_left _ _) (le_max_right _ _) hf (cells_count _ _ _) ?_
  intro k hk'
  have h₀ : (((cells (v (ρ n)) d u).filter
      (fun i => 3*level k < peak (v (ρ n)) d hσ i (ω n))).card:ℝ) ≤ T k :=
    le_of_not_gt (hn' k hk')
  exact (mul_le_mul_of_nonneg_left h₀ (sq_nonneg _)).trans (counted hc hg hd ha k)

end Critical.Shield.Alarm.OffBall.Source.Rows