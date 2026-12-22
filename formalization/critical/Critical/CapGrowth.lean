import Critical.Shooting
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Scalar cap growth and endpoint signs

The time variable is log(r′/r). Throughout a radial run, q is fixed,
and all means, forcing and jump errors are divided by q. An exit may
occur on either side of an insertion before the final radius.
-/

noncomputable section
namespace Critical.Cap
open Set

variable {s A J x y R B : ℝ}

private def adjusted (A s t z : ℝ) := Real.exp (-2*t) * (s*z - A/2)

/-- Outward drift on one smooth radial subinterval. -/
private theorem radial {a b : ℝ} (hab : a ≤ b) (hs : |s| = 1)
    {f f' : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t ∧ |f' t - 2*f t| ≤ A) :
    adjusted A s a (f a) ≤ adjusted A s b (f b) := by
  let g := fun t => adjusted A s t (f t)
  let g' := fun t => Real.exp (-2*t) * (s*(f' t - 2*f t) + A)
  have hg (t : ℝ) (ht : t ∈ interior (Icc a b)) : HasDerivAt g (g' t) t := by
    rw [interior_Icc] at ht
    have hu := ((hasDerivAt_id' t).const_mul (-2:ℝ)).exp
    convert hu.mul (((hf t ht).1.const_mul s).sub_const (A/2)) using 1
    unfold g'
    ring
  have hp (t : ℝ) (ht : t ∈ interior (Icc a b)) : 0 ≤ g' t := by
    rw [interior_Icc] at ht
    have h : |s*(f' t-2*f t)| ≤ A := by rw [abs_mul,hs,one_mul]; exact (hf t ht).2
    exact mul_nonneg (Real.exp_pos _).le (by linarith only [(abs_le.mp h).1])
  have hg' : ContinuousOn g (Icc a b) := by
    unfold g adjusted
    fun_prop
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hg'
    (fun t ht => (hg t ht).hasDerivWithinAt) hp
  exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- A finite collection of smooth pieces with the sum of absolute jumps
at most J. The endpoint radius ratio squared is R. -/
def Run (A J x y R : ℝ) : Prop :=
  0 ≤ A ∧ ∃ (k : ℕ) (t z e : ℕ → ℝ) (f f' : ℕ → ℝ → ℝ),
    t 0 = 0 ∧ Monotone t ∧ R = Real.exp (2*t k) ∧ z 0 = x ∧ z k = y ∧
    (∑ i ∈ Finset.range k, e i) ≤ J ∧
    ∀ i < k, f i (t i) = z i ∧ ContinuousOn (f i) (Icc (t i) (t (i+1))) ∧
      (∀ u ∈ Ioo (t i) (t (i+1)), HasDerivAt (f i) (f' i u) u ∧ |f' i u - 2*f i u| ≤ A) ∧
      |z (i+1) - f i (t (i+1))| ≤ e i

theorem Run.one_le (h : Run A J x y R) : 1 ≤ R := by
  obtain ⟨_,k,t,_,_,_,_,ht,hm,hr,_⟩ := h
  rw [hr,Real.one_le_exp_iff]
  have h0 := hm (Nat.zero_le k)
  rw [ht] at h0
  positivity

theorem Run.signed (h : Run A J x y R) (hs : |s| = 1) :
    R*(s*x - A/2 - J) ≤ s*y := by
  obtain ⟨hA,k,t,z,e,f,f',ht,hm,hr,hx,hy,hJ,hp⟩ := h
  have hh (m : ℕ) (hmk : m ≤ k) :
      s*x - A/2 - ∑ i ∈ Finset.range m, e i ≤ adjusted A s (t m) (z m) := by
    induction m with
    | zero => simp [ht,hx,adjusted]
    | succ i ih =>
      have hi := ih (Nat.le_of_succ_le hmk)
      obtain ⟨h₀,hc,hf,hj⟩ := hp i hmk
      have hd := radial (hm (Nat.le_succ i)) hs hc hf
      rw [h₀] at hd
      have h0 := hm (Nat.zero_le (i+1))
      rw [ht] at h0
      have he : Real.exp (-2*t (i+1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith only [h0])
      have hu : |Real.exp (-2*t (i+1)) * (s*(z (i+1)-f i (t (i+1))))| ≤ e i := by
        rw [abs_mul,abs_mul,hs,one_mul,abs_of_pos (Real.exp_pos _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) he).trans hj
      rw [Finset.sum_range_succ]
      unfold adjusted at *
      linarith only [hi,hd,(abs_le.mp hu).1]
  have hb := hh k le_rfl
  rw [hy,adjusted,show -2*t k = -(2*t k) by ring,Real.exp_neg,
    ← hr,← div_eq_inv_mul] at hb
  have hR : 0 < R := hr.symm ▸ Real.exp_pos _
  have hb' := (le_div_iff₀ hR).mp hb
  linarith only [hb',hA,mul_le_mul_of_nonneg_left hJ hR.le]

theorem Run.growth (h : Run A J x y R) : R*(|x|-A/2-J) ≤ |y| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    simpa using (h.signed (s := 1) (by norm_num)).trans (by simpa using le_abs_self y)
  · rw [abs_of_nonpos hx]
    simpa using (h.signed (s := -1) (by norm_num)).trans (by simpa using neg_le_abs y)

/-- An endpoint bound forces every earlier radius of a capped prefix
strictly below the larger level. -/
theorem Run.interior (h : Run A J x y R) (hy : |y| ≤ 4*B)
    (hj : A/2+J < B) : |x| < 5*B := by
  by_contra! hbad
  have hx : 0 ≤ |x|-A/2-J := by linarith [abs_nonneg y]
  linarith only [h.growth,hy,hj,hbad,mul_le_mul_of_nonneg_right h.one_le hx]


/-- Normalize by the current q when passing between intervals.
At the first stage the relative variation of q is in [1/3,3].
The second stage changes the screening schedule at the old radius. -/
def Reset (B u x : ℝ) : Prop :=
  ∃ r v : ℝ, 1/3 ≤ r ∧ r ≤ 3 ∧ |v-r*u| ≤ B/12 ∧ |x-v| ≤ B/20

theorem Reset.small {u : ℝ} (h : Reset B u x) (hu : |u| ≤ B) :
    |x| ≤ 4*B := by
  obtain ⟨r,v,hr,hr',hv,hx⟩ := h
  have hh := abs_sub_abs_le_abs_sub v (r*u)
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ r)] at hh
  linarith only [hv,hx,hh,abs_sub_abs_le_abs_sub x v,hu,abs_nonneg u,
    mul_le_mul_of_nonneg_right hr' (abs_nonneg u)]

theorem Reset.sign {u : ℝ} (h : Reset B u x) (hB : 0 < B) (hs : |s| = 1)
    (hu : s*u = B) : B/5 ≤ s*x := by
  obtain ⟨r,v,hr,_,hv,hx⟩ := h
  have h₁ : |s*(v-r*u)| ≤ B/12 := by rw [abs_mul,hs,one_mul]; exact hv
  have h₂ : |s*(x-v)| ≤ B/20 := by rw [abs_mul,hs,one_mul]; exact hx
  have h₃ := mul_le_mul_of_nonneg_right hr hB.le
  rw [← hu] at h₃
  linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1,h₃,hu]

def clip (B z : ℝ) := max (-2*B) (min (2*B) z)

private theorem clip_signed (hs : |s| = 1) (hB : 0 < B) (hb : 2*B ≤ s*y) :
    s*clip B y = 2*B := by
  rcases le_total 0 s with hp | hp
  · rw [abs_of_nonneg hp] at hs
    rw [hs,one_mul] at hb ⊢
    rw [clip,min_eq_left hb,max_eq_right (by linarith)]
  · rw [abs_of_nonpos hp] at hs
    have hs' : s = -1 := by linarith only [hs]
    rw [hs',neg_one_mul] at hb ⊢
    rw [clip,min_eq_right (by linarith),max_eq_left (by linarith)]
    ring

/-- The new radius is reached (R large) or the first exit is reached
earlier. In the latter case the exit level dominates the clipping level. -/
def Bridge (B u v : ℝ) : Prop :=
  ∃ x y A J R : ℝ, Reset B u x ∧ Run A J x y R ∧
    A/2 + J ≤ B/10 ∧ (20 ≤ R ∨ 2*B ≤ |y|) ∧ v = clip B y

theorem Bridge.signed {u v : ℝ} (h : Bridge B u v) (hB : 0 < B) (hs : |s| = 1)
    (hu : s*u = B) : s*v = 2*B := by
  obtain ⟨x,y,A,J,R,hr,ha,hj,he,rfl⟩ := h
  have hx := hr.sign hB hs hu
  have hpos : B/10 ≤ s*x - A/2 - J := by linarith only [hx,hj]
  have hb : 2*B ≤ s*y := by
    rcases he with hR | hY
    · have h₁ := mul_le_mul_of_nonneg_left hpos (zero_le_one.trans ha.one_le)
      have h₂ := mul_le_mul_of_nonneg_right hR (show 0 ≤ B/10 by positivity)
      linarith only [h₁,h₂,ha.signed hs]
    · have hsy : 0 ≤ s*y := (mul_nonneg (zero_le_one.trans ha.one_le)
        (le_trans (by positivity) hpos)).trans (ha.signed hs)
      rw [← abs_of_nonneg hsy,abs_mul,hs,one_mul]
      exact hY
  exact clip_signed hs hB hb


open Filter Topology

/-- Near a point not reaching the outer level one can use the continuous
terminal mean on the whole neighborhood. Near an exit use the continuous
mean at the first *intermediate* level 3B and the outward estimate
on each of the remaining radial runs. -/
def Prefixes (B : ℝ) (F : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∀ x ∈ D, ∃ t : ℝ → ℝ, ContinuousWithinAt t D x ∧
    ((∀ᶠ z in 𝓝[D] x, F z = clip B (t z)) ∨
      (3*B ≤ |t x| ∧ ∀ᶠ z in 𝓝[D] x, ∃ y A J R : ℝ,
        Run A J (t z) y R ∧ A/2+J ≤ B/2 ∧ F z = clip B y))

theorem Prefixes.continuous {F : ℝ → ℝ} {D : Set ℝ} (h : Prefixes B F D)
    (hB : 0 < B) : ContinuousOn F D := by
  intro x hx
  obtain ⟨t,hc,he | ⟨ht,hh⟩⟩ := h x hx
  · have hcont : ContinuousWithinAt (fun z => clip B (t z)) D x :=
      continuousWithinAt_const.max (continuousWithinAt_const.min hc)
    exact hcont.congr_of_eventuallyEq he (he.self_of_nhdsWithin hx)
  obtain ⟨s,hs,hs'⟩ : ∃ s : ℝ, |s| = 1 ∧ s*t x = |t x| := by
    rcases le_total 0 (t x) with hpos | hpos
    · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg hpos]⟩
    · exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos hpos]⟩
  have ha : 5*B/2 < s*t x := by linarith only [hs',ht,hB]
  have hb : ∀ᶠ z in 𝓝[D] x, 5*B/2 < s*t z :=
    (continuousWithinAt_const.mul hc).tendsto.eventually (lt_mem_nhds ha)
  have he : ∀ᶠ z in 𝓝[D] x, F z = s * (2*B) := by
    filter_upwards [hh,hb] with z hz htz
    obtain ⟨y,A,J,R,hr,hj,hf⟩ := hz
    have hu : 2*B ≤ s*t z - A/2-J := by linarith only [htz,hj]
    have hr' := mul_le_mul_of_nonneg_right hr.one_le (show 0 ≤ s*t z-A/2-J by
      linarith only [hu,hB])
    have hv : 2*B ≤ s*y := by linarith only [hu,hr',hr.signed hs]
    have hs2 : s*s = 1 := by rw [← sq,← sq_abs,hs,one_pow]
    rw [hf,← clip_signed hs hB hv,← mul_assoc,hs2,one_mul]
  exact continuousWithinAt_const.congr_of_eventuallyEq he (he.self_of_nhdsWithin hx)

open Shooting

/-- From smooth-slice drift, insertion errors, the relative q and
reset bounds, and continuity of the clipped records, obtain the
hypotheses for the nested-interval argument of §12. -/
theorem strips {F : ℕ → ℝ → ℝ} {I : Interval} {k : ℕ} (hB : 0 < B)
    (h₀ : Crossing B (F 0) I)
    (hs : ∀ n < k, ∀ J, Admissible B F I n J →
      Prefixes B (F (n+1)) (points J) ∧
      ∀ z ∈ points J, |F n z| = B → Bridge B (F n z) (F (n+1) z)) :
    Strips B F I k := by
  refine ⟨hB,h₀,?_⟩
  intro n hn J hJ
  obtain ⟨hc,he⟩ := hs n hn J hJ
  have hl := he J.1 (left_mem_Icc.mpr hJ.band.ordered) (by rw [hJ.band.left,abs_of_pos hB])
  have hr := he J.2 (right_mem_Icc.mpr hJ.band.ordered)
    (by rw [hJ.band.right,abs_neg,abs_of_pos hB])
  have hl' := hl.signed hB (s := 1) (by norm_num) (by rw [one_mul,hJ.band.left])
  have hr' := hr.signed hB (s := -1) (by norm_num) (by rw [neg_one_mul,hJ.band.right,neg_neg])
  exact ⟨hJ.band.ordered,hc.continuous hB,by linarith only [hl',hB],by linarith only [hr',hB]⟩


/-- The two outer faces at the physical cutoff. A is the dimensionless
forcing bound and J is the dimensionless total insertion error. -/
def Face (B s v : ℝ) : Prop :=
  ∃ x y A J R : ℝ, 100*B ≤ s*x ∧ Run A J x y R ∧ A/2 + J ≤ B/2 ∧ v = clip B y

theorem Face.sign {v : ℝ} (h : Face B s v) (hs : |s| = 1) (hB : 0 < B) :
    s*v = 2*B := by
  obtain ⟨x,y,A,J,R,hx,hr,hj,rfl⟩ := h
  have ht := mul_le_mul_of_nonneg_right hr.one_le (show 0 ≤ s*x-A/2-J by
    linarith only [hx,hj,hB])
  exact clip_signed hs hB (by linarith only [ht,hr.signed hs,hx,hj,hB])

/-- The deterministic midpoint lies in every target strip. This starts
with radial trajectories on the original mass box; continuity of the
clipped family is derived at every stage from finite prefixes. -/
theorem midpoint {F : ℕ → ℝ → ℝ} {I : Interval} {k : ℕ} (hB : 0 < B)
    (ho : I.1 ≤ I.2) (hp : Prefixes B (F 0) (points I))
    (hl : Face B 1 (F 0 I.1)) (hr : Face B (-1) (F 0 I.2))
    (hs : ∀ n < k, ∀ J, Admissible B F I n J →
      Prefixes B (F (n+1)) (points J) ∧
      ∀ z ∈ points J, |F n z| = B → Bridge B (F n z) (F (n+1) z)) :
    baseMass B F I k ∈ points I ∧ ∀ i ≤ k, |F i (baseMass B F I k)| ≤ B := by
  have h₀ : Crossing B (F 0) I :=
    ⟨ho,hp.continuous hB,by linarith only [hl.sign abs_one hB,hB],
      by linarith only [hr.sign (by norm_num) hB,hB]⟩
  exact (strips hB h₀ hs).baseMass_spec

end Critical.Cap
