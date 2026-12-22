import Critical.RecordField
import Critical.Microscopic

/-!
§4. Choose the microscopic time on an entire strip at once.
The clipping threshold B and the unscaled mass bound L are fixed.
The same microscopic prescription is used at the physical cutoff
and on every complete dyadic record.
-/
noncomputable section
namespace Critical.Seed
open Filter Topology
set_option maxHeartbeats 420000

def micro (L B : ℝ) (i : Cutoff) :=
  Real.exp (-2*((⌊i.length⌋₊:ℝ)+1)) / (8*(L+B+1))

variable {L B β N : ℝ} {i : Cutoff}

theorem inv_sq (i : Cutoff) : 1/i.ε^2 = Real.exp (2*i.length) := by
  rw [two_mul,Real.exp_add,← sq,
    show Real.exp i.length = 1/i.ε from Real.exp_log (one_div_pos.mpr i.positive),
    div_pow,one_pow]

theorem micro_pos (hl : 0 ≤ L) (hb : 0 < B) (i : Cutoff) : 0 < micro L B i :=
  div_pos (Real.exp_pos _) (by positivity)

theorem micro_bound (hl : 0 ≤ L) (hb : 0 < B) (i : Cutoff) :
    micro L B i * (L/i.ε^2+B/i.ε^2) ≤ 1/8 := by
  have hc : 0 < 8*(L+B+1) := by positivity
  have hu := Nat.lt_floor_add_one i.length
  have hs : Real.exp (-2*((⌊i.length⌋₊:ℝ)+1)) * Real.exp (2*i.length) ≤ 1 := by
    rw [← Real.exp_add,Real.exp_le_one_iff]
    linarith only [hu]
  rw [micro,← add_div,← mul_one_div (L+B),inv_sq,div_mul_eq_mul_div,div_le_iff₀ hc]
  linarith only [mul_le_mul_of_nonneg_right hs (add_nonneg hl hb.le)]

theorem micro_top (hl : 0 ≤ L) (hb : 0 < B) (hβ : β ≤ 1) (hN : 0 ≤ N) (hn : N ≤ i.length) :
    micro L B i ≤ Real.exp (-2*β*N) := by
  have h₁ : 1 ≤ 8*(L+B+1) := by linarith only [hl,hb]
  have hβ' : β*N ≤ i.length := (mul_le_of_le_one_left hN hβ).trans hn
  unfold micro
  exact (div_le_self (Real.exp_pos _).le h₁).trans (Real.exp_le_exp.mpr
    (by linarith only [hβ',Nat.lt_floor_add_one i.length]))

theorem micro_bottom (hl : 0 ≤ L) (hb : 0 < B) (hn : 8*(L+B+1)+2 ≤ N)
    (hi : i.length ≤ 2*N) : Real.exp (-6*N) ≤ micro L B i := by
  have hd : 0 < 8*(L+B+1) := by positivity
  have he : 8*(L+B+1) ≤ Real.exp (2*N-2) := by
    linarith only [hd,hn,Real.add_one_le_exp (2*N-2)]
  rw [micro,le_div_iff₀ hd]
  refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [hi,Nat.floor_le i.length_pos.le]

theorem point_mass {c : ℝ} (hi : i.length = N) (hm : |c| ≤ L*Real.exp (2*N)) :
    |c-1| ≤ (L+1)/i.ε^2 := by
  have ht := Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) i.length_pos.le)
  rw [← mul_one_div (L+1),inv_sq]
  rw [← hi] at hm
  exact (abs_sub _ _).trans (by rw [abs_one]; linarith only [ht,hm])

end Critical.Seed
