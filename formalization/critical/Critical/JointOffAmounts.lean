import Critical.JointOffMesh
import Critical.LocalUpperTests

/-! The recurrence for the actual clipped decisions. The supremum
compares tapes which agree on the specified ball, and is taken over
all possible centres at once. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {β N τ n : ℝ} {s : Seed.Setup β} (i : Cutoff) (m : Method s)
  (r : Seed.Mesh s N τ) (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol)
  (hn : 0 < n) (j : ℕ)

def rangeAt (k : ℕ) (R : ℝ) : Set ℝ :=
  {t | ∃ (x : UnitTorus) (u v : Tape j), matchOn j u v x R ∧
    t = |m.amount i r B c d a hn j k u x - m.amount i r B c d a hn j k v x|}

def osc (k : ℕ) (R : ℝ) := sSup (rangeAt i m r B c d a hn j k R)

theorem zero_mem (k : ℕ) (R : ℝ) : 0 ∈ rangeAt i m r B c d a hn j k R :=
  ⟨0,0,0,fun _ _ _ => rfl,by rw [sub_self,abs_zero]⟩

theorem rangeAt_le (k : ℕ) (R : ℝ) : 1 ∈ upperBounds (rangeAt i m r B c d a hn j k R) := by
  rintro t ⟨x,u,v,_,rfl⟩
  let p := (m.replay r a j n).paint r hn (base i B c d j)
  have h := p.range k u x
  have g := p.range k v x
  change |p.m k u x-p.m k v x| ≤ 1
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,g.1,g.2]

theorem osc_nonneg (k : ℕ) (R : ℝ) : 0 ≤ osc i m r B c d a hn j k R :=
  le_csSup ⟨1,rangeAt_le i m r B c d a hn j k R⟩ (zero_mem i m r B c d a hn j k R)

theorem osc_unit (k : ℕ) (R : ℝ) : osc i m r B c d a hn j k R ≤ 1 :=
  csSup_le ⟨0,zero_mem i m r B c d a hn j k R⟩ fun _ h => rangeAt_le i m r B c d a hn j k R h

variable {j} {R K δ C b L D : ℝ} {u v : Tape j} {x : UnitTorus}

theorem osc_bound (k : ℕ) (hx : matchOn j u v x R) :
    |m.amount i r B c d a hn j k u x - m.amount i r B c d a hn j k v x| ≤
      osc i m r B c d a hn j k R :=
  le_csSup ⟨1,rangeAt_le i m r B c d a hn j k R⟩ ⟨x,u,v,hx,rfl⟩

variable {i m r B c d a hn}

theorem compare_osc (h : m.Trials i r B c d a hn j δ K C b)
    (hd : 0 < δ) (hC : 0 < C) (hL : 0 < L) (hs : Switch L) (hj : j < r.k)
    (hD : 4 < D) {k : ℕ} (hk : k ≤ j) (hx : matchOn j u v x R)
    (hr : D * max 3 m.width.B * radius r k ≤ R) :
    let F := osc i m r B c d a hn j
    let V := ∑ l ∈ Finset.range k, (radius r k/radius r l)^2*F l ((1-2/D)*R)
    |m.amount i r B c d a hn j k u x - m.amount i r B c d a hn j k v x| ≤
     m.switchCost L * (C*Real.exp (-(b/D*(R/radius r k))) + fee K δ*(s.M*V)) := by
  intro F V
  have hD₀ : 0 < D := by linarith
  have hw := radius_pos r k
  have ha : max 3 m.width.B * radius r k ≤ R/D :=
    (le_div_iff₀ hD₀).mpr (by linarith only [hr])
  have he : 3*radius r k ≤ R/D :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hw.le).trans ha
  have he' : m.width.B*radius r k ≤ R/D :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hw.le).trans ha
  have h₃ : 0 < max (3:ℝ) m.width.B := by
    exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr' : 0 < R := lt_of_lt_of_le (by positivity) hr
  let S := (1-2/D)*R
  have hS : 0 ≤ S := mul_nonneg (sub_nonneg.mpr ((div_le_one hD₀).mpr (by linarith))) hr'.le
  have h₀ : 2*(R/D)+S = R := by unfold S; ring
  have hη : jitter r j n k u x = jitter r j n k v x := by
    have hh := hx (channel j k) x (show dist x x ≤ R by simpa using hr'.le)
    simp only [jitter,ContinuousMap.comp_apply,ContinuousMap.coe_mk,hh]
  have hF := osc_nonneg i m r B c d a hn j
  have hv : 0 ≤ V := Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (hF _ _)
  unfold amount
  rw [Rule.equation]
  apply m.mask_diff r a k (m.startAt i r B c d a hn j k) (jitter r j n k) hs hL.le hη
  intro y hy
  change dist y x ≤ 2*radius r k at hy
  have h₁ := hx.shrink (y := y) (ρ := R/D) (by linarith only [he,hy,hS,h₀,hw])
  have h₂ (l : ℕ) (hl : l < k) (z : UnitTorus)
      (hz : z ∈ testing (R/D + Real.sqrt (r.t (l+1))) y) :
      |m.amount i r B c d a hn j l u z - m.amount i r B c d a hn j l v z| ≤ F l S := by
    have hlt : radius r l ≤ radius r k :=
      Real.sqrt_le_sqrt (r.increasing (Nat.succ_le_succ hl.le) (by omega))
    change dist z y ≤ R/D + radius r l at hz
    exact osc_bound i m r B c d a hn l (hx.shrink
      (by linarith only [dist_triangle z y x,hlt,hy,hz,h₀,he]))
  have hsum := (m.replay r a j n).sum_error r hn (base i B c d j) k
    (r.pos (k+1)) (h₁.base i B c d) (fun l => F l S) (fun _ _ => hF _ _) h₂
  have heq : (∑ l ∈ Finset.range k, s.M*(r.t (k+1)/r.t (l+1))*F l S) = s.M*V := by
    unfold V
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [div_pow,radius,radius,Real.sq_sqrt (r.pos _).le,Real.sq_sqrt (r.pos _).le,mul_assoc]
  rw [heq] at hsum
  rw [show Real.exp (-(b/D*(R/radius r k))) = Cascade.weight b (R/D/Real.sqrt (r.t (k+1)))
      by unfold radius Cascade.weight; congr 1; ring]
  exact h.test hd hC hk he' (mul_nonneg s.nonneg hv) hsum

end Critical.Shield.Alarm.OffBall.Collar
