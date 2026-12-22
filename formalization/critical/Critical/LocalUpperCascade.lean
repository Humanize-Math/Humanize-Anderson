import Critical.LocalUpperTests
import Critical.LocalUpperIndep

/-! Exponential locality on every full mesh interval, followed by a
single comparison across the possibly shortened terminal interval.
The final separation constant is chosen independently of n and N. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

open Cascade
namespace Method
variable {β N τ n K δ C b L : ℝ} {s : Setup β}
  {i : Cutoff} {m : Method s} {r : Mesh s N τ} {B c : ℝ}
  {d : Kinetic} {a : RealAxis.HeatSymbol} {hn : 0 < n} {j : ℕ}

private theorem gain_radius (p : Plan s m.width.B (m.switchCost L) (fee K δ) C b 0)
    {R : ℝ} (hr : 0 < R) {k : ℕ} (hj : k+1 < r.k)
    (hR : p.A ≤ R / Real.sqrt (r.t (k+1))) {l : ℕ} (hl : l < k) :
    p.A ≤ p.q*R/Real.sqrt (r.t (l+1)) := by
  have hw := Real.sqrt_pos.mpr (r.pos (k+1))
  have hv := Real.sqrt_pos.mpr (r.pos (l+1))
  have ht := Real.sqrt_pos.mpr (r.pos k)
  have he : Real.sqrt (r.t (k+1)) = Real.sqrt (1+s.g) * Real.sqrt (r.t k) := by
    rw [← r.full k hj,Real.sqrt_mul (add_pos zero_lt_one s.ratio).le]
  refine hR.trans ((div_le_div_iff₀ hw hv).mpr ?_)
  rw [he,mul_comm p.q R,mul_assoc R]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  rw [← mul_assoc]
  exact (Real.sqrt_le_sqrt (r.increasing hl (Nat.le_of_lt (Nat.lt_of_succ_lt hj)))).trans
    (le_mul_of_one_le_left ht.le p.gain.le)

theorem Trials.locality (h : m.Trials i r B c d a hn j δ K C b)
    (hd : 0 < δ) (hC : 0 < C) (hL : 0 < L) (hs : Switch L) (hj : j < r.k)
    (p : Plan s m.width.B (m.switchCost L) (fee K δ) C b 0)
    {u v : Tape j} {k : ℕ} (hk : k ≤ j) (hfull : k+1 < r.k)
    {x : UnitTorus} {R : ℝ} (hr : 0 < R)
    (hR : p.A ≤ R / Real.sqrt (r.t (k+1))) (hx : matchOn j u v x R) :
    |m.amount i r B c d a hn j k u x - m.amount i r B c d a hn j k v x| ≤
      Cascade.weight p.c (R/Real.sqrt (r.t (k+1))) := by
  induction k using Nat.strong_induction_on generalizing x R with
  | h k ih =>
    have he := Cascade.inside r zero_lt_one p.hc p.he p.hq p.upper p.budget hr k hfull hR
    have hu : jitter r j n k u x = jitter r j n k v x := by
      have hh := hx (channel j k) x (show dist x x ≤ R by simpa using hr.le)
      simp only [jitter,ContinuousMap.comp_apply,ContinuousMap.coe_mk,hh]
    have ht := h.response hd hC hk hj p hx hr hR (mul_pos p.he (Cascade.weight_pos _ _)).le he
      (fun l hl z hz => ih l hl (hl.le.trans hk) (by omega) (mul_pos p.hq hr)
        (gain_radius p hr hfull hR hl) hz)
    unfold amount
    rw [Rule.equation]
    exact (m.mask_diff r a k (m.startAt i r B c d a hn j k) (jitter r j n k)
      hs hL.le hu ht).trans (p.next _ hR)

theorem Trials.stable (h : m.Trials i r B c d a hn j δ K C b)
    (hd : 0 < δ) (hC : 0 < C) (hL : 0 < L) (hs : Switch L) (hj : j < r.k)
    (p : Plan s m.width.B (m.switchCost L) (fee K δ) C b 0)
    {U : ℝ} (hU : 0 < U) (ha : p.A ≤ U) (hq : p.A ≤ p.q*U)
    (ht : C*Cascade.weight (b*p.θ) U + fee K δ*(Cascade.cost s 1 p.η*Cascade.weight (p.c*p.q) U) ≤
      min (1/2) (10*s.δ/4)) (x : UnitTorus) :
    m.Stable i r B c d a hn j x (U*Real.sqrt (r.t (j+1))) := by
  let w := Real.sqrt (r.t (j+1))
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  let R := U*w
  have hr : 0 < R := mul_pos hU hw
  have hrw : R / Real.sqrt (r.t (j+1)) = U := mul_div_cancel_right₀ _ hw.ne'
  have hR : p.A ≤ R / Real.sqrt (r.t (j+1)) := ha.trans_eq hrw.symm
  have he := Cascade.all_steps r zero_lt_one p.hc p.he p.hq p.upper p.budget hr j hj hR
  intro u v huv y hy
  have hx : matchOn j u v x R := fun k z hz =>
    congrArg (fun f : RegionalNoiseSample (testing R x) => f ⟨z,hz⟩) (congrFun huv k)
  have hh := h.response hd hC le_rfl hj p hx hr hR
    (mul_pos (Cascade.cost_pos s zero_lt_one p.he) (Cascade.weight_pos _ _)).le he
  have hl (l : ℕ) (hl : l < j) : p.A ≤ p.q*R/Real.sqrt (r.t (l+1)) := by
    have hv := Real.sqrt_pos.mpr (r.pos (l+1))
    have hm := Real.sqrt_le_sqrt (r.increasing (Nat.succ_le_succ hl.le) hj)
    exact hq.trans ((le_of_eq (by rw [mul_div_assoc,hrw] :
      p.q*U = p.q*R/Real.sqrt (r.t (j+1)))).trans
      (div_le_div_of_nonneg_left (mul_pos p.hq hr).le hv hm))
  have hv := hh (fun l hlj z hz => h.locality hd hC hL hs hj p hlj.le
    (by omega) (mul_pos p.hq hr) (hl l hlj) hz) y hy a (Or.inl rfl)
  rw [hrw] at hv
  exact ⟨hv.1.trans (ht.trans (min_le_left _ _)),hv.2.trans (ht.trans (min_le_right _ _))⟩

theorem uniform_stability (m : Method s) (K : ℝ) (hd : 0 < δ) (hC : 0 < C) (hb : 0 < b) :
    ∃ U : ℝ, 0 < U ∧ ∀ {N τ n : ℝ} (i : Cutoff) (r : Mesh s N τ)
      (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ),
      j < r.k → m.Trials i r B c d a hn j δ K C b →
      ∀ x : UnitTorus, m.Stable i r B c d a hn j x (U*Real.sqrt (r.t (j+1))) := by
  obtain ⟨L,hL,hs⟩ := switch_exists
  obtain ⟨p⟩ := Cascade.plan s m.width.B 0 (m.switchCost_pos hL) (fee_pos K δ) hC hb
  have he : 0 < min (1/2) (10*s.δ/4) := by have := s.pos; positivity
  obtain ⟨U,hU,ha,hq,ht⟩ := p.terminal (fee_pos _ _) hC hb he
  refine ⟨U,hU,?_⟩
  intro N τ n i r B c d a hn j hj h
  exact h.stable hd hC hL hs hj p hU ha hq ht

end Method
end Critical.Shield
