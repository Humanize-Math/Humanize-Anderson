import Critical.JointGreedy

/-! Iteration with an additive exceptional probability. The earlier
intersection can be taken from separated regions or from a small
ball. The error accumulates linearly in the number of selected levels. -/
noncomputable section
namespace Critical.Shield.Method.Cloud
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x : ℕ → UnitTorus} {w : ℕ → ℝ} {a e : ℝ} {h : ℕ} {E : ℕ → Set Ω}

def split (x : ℕ → UnitTorus) (w : ℕ → ℝ) (h : ℕ) (s : Finset ℕ) :=
  (gaps h s ∧ together x w s) ∨ far x w s

theorem split.mono {s t : Finset ℕ} (a : split x w h s) (b : t ⊆ s) : split x w h t :=
  a.imp (fun v => ⟨v.1.mono b,together.mono _ _ v.2 b⟩) (fun v => far.mono _ _ v b)

def simultaneous (E : ℕ → Set Ω) (s : Finset ℕ) := ⋂ j ∈ s, E j

def control (μ : Measure Ω) (E : ℕ → Set Ω) (x : ℕ → UnitTorus) (w : ℕ → ℝ)
    (a e : ℝ) (h : ℕ) (s : Finset ℕ) : Prop :=
  ∀ j ∈ s, ∀ t ⊆ s, (∀ l ∈ t, l < j) → split x w h (Insert.insert j t) →
    μ.real (E j ∩ simultaneous E t) ≤ a*μ.real (simultaneous E t)+e

theorem joint {s : Finset ℕ} (hc : control μ E x w a e h s) (ha : 0 ≤ a)
    (ha' : a ≤ 1) (he : 0 ≤ e)
    (t : Finset ℕ) (ht : t ⊆ s) (hf : split x w h t) :
    μ.real (simultaneous E t) ≤ a^t.card+t.card*e := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with h₀|h₀
    · simp [h₀,simultaneous]
    let j := t.max' h₀
    have hj : j ∈ t := t.max'_mem h₀
    let u := t.erase j
    have hu : u ⊂ t := Finset.erase_ssubset hj
    have hu' : Insert.insert j u = t := Finset.insert_erase hj
    have hc' : t.card = u.card+1 := by
      exact (congrArg Finset.card hu').symm.trans
        (Finset.card_insert_of_not_mem (Finset.not_mem_erase _ _))
    have hj' (l) (hl : l ∈ u) : l < j :=
      lt_of_le_of_ne (t.le_max' l (hu.1 hl)) (Finset.mem_erase.mp hl).1
    have step := hc j (ht hj) u (hu.1.trans ht) hj' (hu'.symm ▸ hf)
    have hsub := ih u hu (hu.1.trans ht) (hf.mono hu.1)
    have heq : simultaneous E t = E j ∩ simultaneous E u :=
      (congrArg (simultaneous E) hu'.symm).trans (Finset.set_biInter_insert _ _ _)
    rw [heq,hc',pow_succ,Nat.cast_succ]
    exact step.trans ((add_le_add (mul_le_mul_of_nonneg_left hsub ha) le_rfl).trans
      (by linarith only [mul_le_mul_of_nonneg_right ha' (show 0 ≤ (u.card:ℝ)*e by positivity)]))

theorem crowded {s : Finset ℕ} (hc : control μ E x w a e h s) (ha : 0 ≤ a)
    (ha' : a ≤ 1) (he : 0 ≤ e) (hw : ∀ i, 0 ≤ w i)
    (k : ℕ) (hk : 0 < k) (hm : (h+1)*k*k ≤ s.card) :
    μ.real (simultaneous E s) ≤ a^k+k*e := by
  obtain ⟨t,ht,ht',hf⟩ : ∃ t ⊆ s, t.card = k ∧ split x w h t := by
    rcases greedy x w hw h k k s hm hk with ⟨t,ht,ht',hf⟩|⟨t,ht,ht',hf⟩
    · exact ⟨t,ht,ht',Or.inl hf⟩
    exact ⟨t,ht,ht',Or.inr hf⟩
  have hs : simultaneous E s ⊆ simultaneous E t :=
    fun z hz => Set.mem_iInter₂.mpr (fun l hl => Set.mem_iInter₂.mp hz l (ht hl))
  exact (measureReal_mono hs).trans (by simpa only [ht'] using joint hc ha ha' he t ht hf)

end Critical.Shield.Method.Cloud

