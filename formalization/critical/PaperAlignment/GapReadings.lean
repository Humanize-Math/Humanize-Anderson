import PaperAlignment.GapTrials

/-! A quantitative radius for both scores and both Rayleigh comparisons,
including the last interval even when it is arbitrarily short. -/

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

variable {u v : Tape j} {x : UnitTorus} {E : ℝ}

theorem Trials.readings (h : m.Trials i r B c d a hn j δ K C b)
    (hd : 0 < δ) (hC : 0 < C) (hL : 0 < L) (hs : Switch L) (hj : j < r.k)
    (p : Plan s m.width.B (m.switchCost L) (fee K δ) C b 0)
    {U : ℝ} (hU : 0 < U) (ha : p.A ≤ U) (hq : p.A ≤ p.q*U)
    (hx : matchOn j u v x (U*Real.sqrt (r.t (j+1)))) :
    ∀ y, dist y x ≤ 2*Real.sqrt (r.t (j+1)) →
      m.Compared i r B c d a hn j j u v y
        (C*Cascade.weight (b*p.θ) U + fee K δ*(Cascade.cost s 1 p.η*Cascade.weight (p.c*p.q) U)) := by
  let w := Real.sqrt (r.t (j+1))
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  let R := U*w
  have hr : 0 < R := mul_pos hU hw
  have hrw : R / Real.sqrt (r.t (j+1)) = U := mul_div_cancel_right₀ _ hw.ne'
  have hR : p.A ≤ R / Real.sqrt (r.t (j+1)) := ha.trans_eq hrw.symm
  have he := Cascade.all_steps r zero_lt_one p.hc p.he p.hq p.upper p.budget hr j hj hR
  intro y hy
  have hh := h.response hd hC le_rfl hj p hx hr hR
    (mul_pos (Cascade.cost_pos s zero_lt_one p.he) (Cascade.weight_pos _ _)).le he
  have hl (l : ℕ) (hl : l < j) : p.A ≤ p.q*R/Real.sqrt (r.t (l+1)) := by
    have hv := Real.sqrt_pos.mpr (r.pos (l+1))
    have hm := Real.sqrt_le_sqrt (r.increasing (Nat.succ_le_succ hl.le) hj)
    exact hq.trans ((le_of_eq (by rw [mul_div_assoc,hrw] :
      p.q*U = p.q*R/Real.sqrt (r.t (j+1)))).trans
      (div_le_div_of_nonneg_left (mul_pos p.hq hr).le hv hm))
  have hv := hh (fun l hlj z hz => h.locality hd hC hL hs hj p hlj.le
    (by omega) (mul_pos p.hq hr) (hl l hlj) hz) y hy
  rwa [hrw] at hv

def flag (i : Cutoff) (m : Method s) (r : Mesh s N τ)
    (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ) :=
  (m.test r a n j (m.startAt i r B c d a hn j j)).F

def Decisions (i : Cutoff) (m : Method s) (r : Mesh s N τ)
    (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)
    (u v : Tape j) (x : UnitTorus) (E : ℝ) : Prop :=
  |m.flag i r B c d a hn j u x - m.flag i r B c d a hn j v x| ≤ E ∧
  |m.amount i r B c d a hn j j u x - m.amount i r B c d a hn j j v x| ≤ E

def switchFee (m : Method s) (L : ℝ) :=
  max (L/m.H+L/(10*s.δ)) (m.switchCost L)

theorem switchFee_pos (m : Method s) (hL : 0 < L) : 0 < m.switchFee L :=
  (m.switchCost_pos hL).trans_le (le_max_right _ _)

private theorem paired_readings {a b c d E : ℝ} (h : |a-b| ≤ E) (g : |c-d| ≤ E) :
    |min a c - min b d| ≤ E :=
  (abs_min_sub_min_le_max _ _ _ _).trans (max_le h g)

theorem decisions_of_readings (hL : 0 < L) (hs : Switch L) (hE : 0 ≤ E)
    (he : jitter r j n j u x = jitter r j n j v x)
    (h : ∀ y, dist y x ≤ 2*Real.sqrt (r.t (j+1)) → m.Compared i r B c d a hn j j u v y E) :
    m.Decisions i r B c d a hn j u v x (m.switchFee L * E) := by
  constructor
  · have hh := h x (by rw [dist_self]; positivity)
    obtain ⟨h₂,h₃⟩ := hh _ (Or.inr rfl)
    exact (hs.decision_bound hL.le m.pos (mul_pos (by norm_num : (0:ℝ) < 10) s.pos)
      (paired_readings (hh _ (Or.inl rfl)).1 h₂) h₃).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hE)
  · unfold amount
    rw [Rule.equation]
    exact (m.mask_diff r a j (m.startAt i r B c d a hn j j) (jitter r j n j)
      hs hL.le he h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hE)

theorem decisions_unit :
    m.Decisions i r B c d a hn j u v x 1 := by
  have pair {z z' : ℝ} (h : z ∈ Set.Icc (0:ℝ) 1) (h' : z' ∈ Set.Icc (0:ℝ) 1) :
      |z-z'| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ h'.1).trans h.2, (sub_le_self _ h.1).trans h'.2⟩
  let f := m.test r a n j (m.startAt i r B c d a hn j j)
  refine ⟨pair (f.range u x) (f.range v x),?_⟩
  unfold amount
  rw [Rule.equation]
  exact pair (f.mask_range m.d _ (jitter r j n j) u x)
    (f.mask_range m.d _ (jitter r j n j) v x)

end Method
end Critical.Shield
