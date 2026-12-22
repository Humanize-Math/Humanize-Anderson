import Critical.StripSlot

/-! Count the grid in a real interval. The constants allow the extended
top interval of the recorded path as well as a dyadic interval. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}

namespace Grid

variable {m n : ℕ} {N : ℝ}

theorem finite (hm : 0 < m) (hmn : m ≤ n) (ha : -(n:ℝ)-1 ≤ a)
    (ha' : a ≤ -(n:ℝ)) (hb : -(m:ℝ)-1 ≤ b) (hb' : b ≤ -(m:ℝ)) (hab : a ≤ b) :
    ∃ p : Grid a b, 0 < p.n ∧ p.n ≤ (n-m+1)*n^4 := by
  induction n, hmn using Nat.le_induction generalizing a with
  | base => simpa only [Nat.sub_self,zero_add,one_mul] using one hm ha hab hb'
  | succ n h ih =>
    have hn : 0 < n := hm.trans_le h
    have hh : -(n:ℝ)-1 ≤ b := by
      have hh' : (m:ℝ) ≤ n := by exact_mod_cast h
      linarith
    have he : -((n+1:ℕ):ℝ) = -(n:ℝ)-1 := by push_cast; ring
    obtain ⟨p,hp,hp'⟩ := one (Nat.succ_pos n) ha ha' le_rfl
    obtain ⟨q,hq,hq'⟩ := ih (le_of_eq he.symm) (by rw [he]; linarith) (he.le.trans hh)
    refine ⟨p.join q,Nat.add_pos_left hp _,?_⟩
    change p.n + q.n ≤ _
    have hl := hq'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) 4))
    refine (Nat.add_le_add hp' hl).trans_eq ?_
    rw [show n+1-m+1 = (n-m+1)+1 by omega,add_mul (n-m+1) 1,one_mul,add_comm]

theorem bounded (hn : 1 ≤ N) (ha : -4*N ≤ a) (hab : a ≤ b) (hb : b ≤ -N) :
    ∃ p : Grid a b, 0 < p.n ∧ (p.n:ℝ) ≤ 1280*N^5 := by
  have hm : 1 ≤ -b := by linarith
  have hp : 0 ≤ -a := by linarith
  have hu : 0 ≤ -b := by linarith
  have hlo (t : ℝ) : -(⌊-t⌋₊:ℝ)-1 ≤ t := by linarith only [Nat.lt_floor_add_one (-t)]
  obtain ⟨p,hp',hn'⟩ := finite (show 1 ≤ ⌊-b⌋₊ from Nat.le_floor (by simpa using hm)) (Nat.floor_mono (neg_le_neg hab))
    (hlo a) (by linarith only [Nat.floor_le hp]) (hlo b)
    (by linarith only [Nat.floor_le hu]) hab
  refine ⟨p,hp',?_⟩
  have hl : (⌊-a⌋₊:ℝ) ≤ 4*N := by linarith only [ha,Nat.floor_le hp]
  have h₁ := hn'.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.sub_le ⌊-a⌋₊ ⌊-b⌋₊) 1))
  have h₂ : (p.n:ℝ) ≤ ((⌊-a⌋₊:ℝ)+1)*(⌊-a⌋₊:ℝ)^4 := by exact_mod_cast h₁
  refine h₂.trans ((mul_le_mul (by linarith only [hl,hn] : (⌊-a⌋₊:ℝ)+1 ≤ 5*N)
    (pow_le_pow_left₀ (by positivity) hl 4) (by positivity) (by positivity)).trans_eq ?_)
  ring

end Grid
end Critical.Trajectory
