import Critical.AlarmFluxMixPath
import Critical.AlarmFluxMixClose

/-! Propagate the residual measurement over at most log N units
of time, starting either at the microscopic end or on an earlier arc. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance mixTelescopeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}

local notation "μ" => supply P
variable {A y t C : ℝ} {p l : UnitTorus}

theorem moving_baseline (L : ℕ → ℝ) (e : ℕ → ℝ → ℝ) {j : ℕ}
    {y N S D F G : ℝ} (hn : 2 ≤ N) (hs : 0 ≤ S) (hd : 0 ≤ D) (hf : 0 ≤ F) (hg : 0 ≤ G)
    (hy : y ∈ Icc (L j) (L (j+1))) (ho : ∀ i ≤ j, L i ≤ L (i+1))
    (h₀ : e 0 (L 0) ≤ S)
    (h₁ : ∀ i ≤ j, ∀ x ∈ Icc (L i) (L (i+1)), Real.exp x ≤ Real.exp y / 2 →
      e i x ≤ G*(Real.exp x/Real.exp y))
    (h₂ : ∀ i ≤ j, ∀ x t, L i ≤ x → t ≤ L (i+1) → x ≤ t → t ≤ y →
      e i t ≤ e i x + D*(t-x))
    (h₃ : ∀ i < j, L (i+1) ≤ y → e (i+1) (L (i+1)) ≤ e i (L (i+1)) + F) :
    e j y ≤ (S+G*N⁻¹) + D*Real.log N + j*F := by
  have hn' : 0 < N := by linarith only [hn]
  have hlog := Real.log_nonneg (by linarith only [hn] : 1 ≤ N)
  have hmono (k : ℕ) (hk : k ≤ j) : L k ≤ y := by
    refine le_trans ?_ hy.1
    have hh (i : ℕ) (hi : k ≤ i) (hi' : i ≤ j) : L k ≤ L i := by
      induction i,hi using Nat.le_induction with
      | base => exact le_rfl
      | succ i _ ih => exact (ih (Nat.le_of_succ_le hi')).trans (ho i (Nat.le_of_succ_le hi'))
    exact hh j hk le_rfl
  have start : ∃ i ≤ j, ∃ s ∈ Icc (L i) (L (i+1)), s ≤ y ∧
      y-s ≤ Real.log N ∧ e i s ≤ S+G*N⁻¹ := by
    rcases le_or_gt (y-Real.log N) (L 0) with h|h
    · exact ⟨0,Nat.zero_le _,_,⟨le_rfl,ho _ (Nat.zero_le _)⟩,hmono _ (Nat.zero_le _),
        by linarith only [h],h₀.trans (le_add_of_nonneg_right (by positivity))⟩
    let s := y-Real.log N
    have hsy : s ≤ y := sub_le_self _ hlog
    have hex : ∃ i, i ≤ j ∧ s ≤ L (i+1) := ⟨j,le_rfl,hsy.trans hy.2⟩
    let i := Nat.find hex
    have hi : i ≤ j ∧ s ≤ L (i+1) := Nat.find_spec hex
    have hi' : L i ≤ s := by
      cases he : i with
      | zero => exact h.le
      | succ k =>
        by_contra! h'
        have hk : i ≤ k := Nat.find_min' hex ⟨by omega,h'.le⟩
        omega
    have hs' : Real.exp s = Real.exp y / N := by unfold s; rw [Real.exp_sub,Real.exp_log hn']
    have hr : Real.exp s ≤ Real.exp y / 2 := hs'.trans_le
      (div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) hn)
    refine ⟨i,hi.1,s,⟨hi',hi.2⟩,hsy,by unfold s; linarith only,
      (h₁ i hi.1 s ⟨hi',hi.2⟩ hr).trans (le_add_of_nonneg_of_le hs ?_)⟩
    rw [hs',show Real.exp y / N / Real.exp y = N⁻¹ by field_simp; ring]
  obtain ⟨i,hi,s,hsi,hsy,hspan,hstart⟩ := start
  have haux (k) (hk : i ≤ k) (hk' : k ≤ j) :
      ∀ t, L k ≤ t → t ≤ L (k+1) → s ≤ t → t ≤ y →
        e k t ≤ e i s + D*(t-s) + k*F := by
    induction k,hk using Nat.le_induction with
    | base =>
      intro t _ ht hst hty
      exact (h₂ i hi s t hsi.1 ht hst hty).trans (le_add_of_nonneg_right (by positivity))
    | succ k hk ih =>
      intro t ht ht' hst hty
      have hks : s ≤ L (k+1) := by
        have hh (l) (hl : i ≤ l) (hl' : l ≤ k) : s ≤ L (l+1) := by
          induction l,hl using Nat.le_induction with
          | base => exact hsi.2
          | succ l _ ih' => exact (ih' (Nat.le_of_succ_le hl')).trans (ho _ (by omega))
        exact hh k hk le_rfl
      have hk₁ : k ≤ j := Nat.le_of_succ_le hk'
      have hky := ht.trans hty
      specialize ih hk₁ (L (k+1)) (ho _ hk₁) le_rfl hks hky
      rw [Nat.cast_succ]
      linarith only [ih,h₃ k hk' hky,h₂ _ hk' _ t le_rfl ht' ht hty]
  exact (haux j hi le_rfl y hy.1 hy.2 hsy le_rfl).trans
    (add_le_add (add_le_add hstart (mul_le_mul_of_nonneg_left hspan hd)) le_rfl)

theorem discrepancy_final (v : Visit (law P : Measure (Space Ω)) scope) (j : ℕ) (x : ℝ)
    (p l : UnitTorus) : discrepancy (full v) x p l j x = ∫ z, |defectSlot v j x p l z| ∂μ := by
  unfold discrepancy
  apply integral_congr_ae
  filter_upwards with z
  unfold defectSlot
  rw [← heatPoint_eq,Complex.coe_smul,map_sub,map_smul,smul_eq_mul]

end Critical.Shield.Alarm.OffBall.Source.Mark

