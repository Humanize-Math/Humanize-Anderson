import FixedMass.PhysicalTerminalScheduleGeometry
import FixedMass.PhysicalTerminalContinuationClockPrefix

/-! Entry into the geometrical rare scales from the actual terminal
continuation clock, including the last partial interval. -/

open Filter MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

theorem physicalTerminalShootingClock_radius_brackets {c a ε u : ℝ} (hc : 0 < c) (ha : 1 < a)
    (hε : 0 < ε) (hFit : c*ε ≤ terminalPhysicalRadius ε)
    {i : ℕ} (hi : i ≤ screeningCount (c*ε) a (terminalPhysicalRadius ε)) (hu : u ∈ Icc (0:ℝ) 1) :
    let S := terminalPhysicalClock c ε
    let s := physicalTerminalShootingClock a S
    let r := (c*ε)*Real.exp (s i+(s (i+1)-s i)*u)
    (c*ε)*a^i ≤ r ∧ r ≤ (c*ε)*a^(i+1) ∧ r ≤ terminalPhysicalRadius ε := by
  intro S s r
  let r₀ := c*ε
  let R := terminalPhysicalRadius ε
  let k := screeningCount r₀ a R
  let t (j : ℕ) := (j:ℝ)*Real.log a
  let T := s i+(s (i+1)-s i)*u
  have hr₀ : 0 < r₀ := mul_pos hc hε
  have hR : r₀*Real.exp S = R := (mul_comm _ _).trans (terminalPhysicalClock_radius_eq hc hε)
  have ht (j : ℕ) : r₀*Real.exp (t j) = r₀*a^j := by
    simp only [t,Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans ha)]
  have hMono : StrictMono (fun x : ℝ ↦ r₀*Real.exp x) :=
    fun _ _ hab ↦ mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hab) hr₀
  obtain ⟨hl,hh⟩ := screeningCount_brackets hr₀ ha hFit
  have hk : t k ≤ S := hMono.le_iff_le.1 ((ht k).le.trans (hl.trans hR.ge))
  have hk' : S ≤ t (k+1) := hMono.le_iff_le.1 (hR.le.trans (hh.le.trans (ht (k+1)).ge))
  have hi' : i ≤ k := hi
  obtain ⟨hT,hTS,_,_,_⟩ := physicalTerminalShootingClock_truncate ha hi' hk hk' hu
  have hT' : T ≤ if i=k then S else t (i+1) := hT.2
  have hTU : T ≤ t (i+1) := hT'.trans (by
    by_cases h : i=k
    · simpa only [if_pos h,h] using hk'
    · exact (if_neg h).le)
  exact ⟨(ht i).ge.trans (hMono.monotone hT.1),
    (hMono.monotone hTU).trans (ht (i+1)).le,(hMono.monotone hTS).trans hR.le⟩

theorem tendsto_physicalTerminalShooting_inverse_radius
    (ε r : ℕ → ℝ) (hε : Tendsto ε atTop cutoffFilter) (hr : ∀ n, 0 < r n)
    (hR : ∀ n, r n ≤ terminalPhysicalRadius (ε n)) :
    Tendsto (fun n ↦ (r n)⁻¹) atTop atTop := by
  have h₀ : Tendsto r atTop (𝓝 0) := squeeze_zero (fun n ↦ (hr n).le) hR
    (tendsto_terminalPhysicalRadius_zero.comp hε)
  apply tendsto_inv_nhdsGT_zero.comp
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within r h₀ (.of_forall hr)

theorem tendsto_physicalTerminalShooting_high_ratio {c : ℝ} (hc : 0 < c) (ε r : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (hZoom : Tendsto (fun n ↦ ε n/r n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ r n/(c*ε n)) atTop atTop := by
  have hInv : Tendsto (fun n ↦ (ε n/r n)⁻¹) atTop atTop := by
    apply tendsto_inv_nhdsGT_zero.comp
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hZoom
      (.of_forall fun n ↦ div_pos (hε n) (hr n))
  refine (hInv.const_mul_atTop (inv_pos.mpr hc)).congr fun n ↦ ?_
  rw [inv_div,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

theorem physicalRoughRareGrid_ceil {ρ : ℝ} (hρ : 0 < ρ) :
    let N := ⌈ρ⁻¹⌉₊
    0 < N ∧ 1/(N:ℝ) ≤ ρ ∧ (ρ ≤ 1 → ρ/2 ≤ 1/(N:ℝ)) := by
  intro N
  have hLow : ρ⁻¹ ≤ (N:ℝ) := Nat.le_ceil _
  have hN : 0 < (N:ℝ) := (inv_pos.mpr hρ).trans_le hLow
  refine ⟨by exact_mod_cast hN,(div_le_iff₀ hN).2 ?_,?_⟩
  · have h := mul_le_mul_of_nonneg_right hLow hρ.le
    simpa only [inv_mul_cancel₀ hρ.ne',mul_comm (N:ℝ) ρ] using h
  · intro hρ₁
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (inv_nonneg.mpr hρ.le)).le hρ.le
    rw [add_mul,inv_mul_cancel₀ hρ.ne',one_mul] at h
    apply (le_div_iff₀ hN).2
    have h' : (N:ℝ)*ρ ≤ 2 := h.trans (by linarith only [hρ₁])
    nlinarith only [h']

end FixedMass
