import Critical.TangentFlatPartition
import Critical.TransitMidLength

noncomputable section
namespace Critical.Tangent.Radii
open Filter Set Topology
set_option maxHeartbeats 420000

variable {β A θ C g : ℝ}

def firstTime (A θ : ℝ) := Real.log (radius A A θ 0)
def middleTime (A β : ℝ) := -Critical.Budget.a * Seed.View.midway β A

structure FlatGrid (A β θ : ℝ) where
  fit : Fit A A θ
  part : Partition (θ*Real.log A) (firstTime A θ) (-β*A)
  middle : ∃ i ≤ part.count, part.time i = middleTime A β
  second : ∃ i ≤ part.count, part.time i = -β*(2*A)

theorem Fit.first_interval (h : Fit A A θ) :
    -2*A ≤ firstTime A θ ∧ firstTime A θ ≤ -A+Real.log A/100 := by
  obtain ⟨hl,hu⟩ := h.brackets (Nat.zero_le _)
  rw [h.time_zero] at hl hu
  have hp := Real.log_pos h.positive
  constructor
  · rw [firstTime,Real.le_log_iff_exp_le (h.pos (Nat.zero_le _))]
    apply le_trans _ hl
    have hh : 2 ≤ Real.exp A := by linarith only [Real.add_one_le_exp A,h.positive]
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [hp]
  exact (Real.log_le_iff_le_exp (h.pos (Nat.zero_le _))).mpr hu

theorem flat_widths (hp : 0 < β) (hb : β ≤ 1/100000000) :
    ∀ᶠ A in atTop, ∀ {θ}, Fit A A θ →
      let d := θ*Real.log A*(θ*Real.log A+1)
      d ≤ middleTime A β-firstTime A θ ∧ d ≤ -β*(2*A)-middleTime A β ∧
        d ≤ -β*A- -β*(2*A) := by
  have ht := (isLittleO_log_rpow_rpow_atTop ((2:ℕ):ℝ) zero_lt_one).tendsto_div_nhds_zero
  filter_upwards [log_cost,ht.eventually (ge_mem_nhds (half_pos hp))] with A ha he θ p d
  have hA := zero_lt_one.trans p.positive
  simp only [Real.rpow_natCast, Real.rpow_one] at he
  have h₁ := (div_le_iff₀ hA).mp he
  have h₂ := ha.2.1
  have h₃ := mul_le_of_le_one_left (zero_le_one.trans h₂) p.power_le
  have h₄ := pow_le_pow_left₀ (mul_nonneg p.power.le (zero_le_one.trans h₂)) h₃ 2
  have h₅ := le_self_pow₀ h₂ (by decide : 2 ≠ 0)
  have hd : d ≤ β*A := by unfold d; linarith only [h₁,h₃,h₄,h₅]
  have hm : middleTime A β = -(1000000*β)*A := by
    unfold middleTime Critical.Budget.a Seed.View.midway
    ring
  rw [hm]
  exact ⟨by linarith only [hd,p.first_interval.2,h₅,ha.2.2,mul_le_mul_of_nonneg_right hb hA.le,hA],
    by linarith only [hd,mul_pos hp hA],by linarith only [hd]⟩

theorem flat_grid (hp : 0 < β) (hb : β ≤ 1/100000000) :
    ∀ᶠ A in atTop, ∀ {θ}, Fit A A θ → Nonempty (FlatGrid A β θ) := by
  filter_upwards [flat_widths hp hb] with A h θ p
  have ht := mul_pos p.power (Real.log_pos p.positive)
  obtain ⟨h₁,h₂,h₃⟩ := h p
  let a := Partition.equal ht h₁
  let b := Partition.equal ht h₂
  let c := Partition.equal ht h₃
  refine ⟨p,(a.join b).join c,⟨a.count,?_,?_⟩,⟨(a.join b).count,?_,?_⟩⟩
  · exact (Nat.le_add_right _ b.count).trans (Nat.le_add_right _ c.count)
  · rw [Partition.left _ _ _ (Nat.le_add_right _ b.count),Partition.left _ _ _ le_rfl,a.stop]
  · exact Nat.le_add_right _ _
  · rw [Partition.left _ _ _ le_rfl,(a.join b).stop]

end Critical.Tangent.Radii
