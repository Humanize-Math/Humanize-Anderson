import Critical.CapCorridor
import Critical.ChartControl

/-!
# The mass measurements at consecutive cutoffs

At the common cutoff one changes only the mass, keeping the matrix and
coupling of the displaced point. Both radii use this same interval.
The final complete dyadic record is retained here even though the path
uses the physical terminal law at that vertex.
-/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Lifts Set
open scoped FixedMass Interval NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000

/-- The weight uses the logarithm of the inverse measurement radius. -/
def signedMean (r : ℝ) (F : ℝ → ℝ) (x : ℝ) := -(r^(1/4:ℝ)) * F x

/-- Physical mass derivative of the unweighted mean. A Lipschitz extension
off the physical interval may be used. The marked estimate is required
only between the prescribed masses. -/
structure MassSlope (F : ℝ → ℝ) (r L α x y : ℝ) : Prop where
  lip : ∃ K : ℝ≥0, LipschitzWith K F
  marked : ∃ D : ℝ → ℝ, (∀ᵐ c : ℝ, HasDerivAt F (D c) c) ∧
    ∀ᵐ c : ℝ, c ∈ uIcc x y →
      |-D c - (L/r)^(1/4:ℝ)| ≤ α * (L/r)^(1/4:ℝ)

private theorem ae_line {x y : ℝ} (h : y - x ≠ 0) {p : ℝ → Prop}
    (hp : ∀ᵐ c : ℝ, p c) : ∀ᵐ t : ℝ, p (x + t * (y-x)) := by
  have ha : ∀ᵐ c : ℝ, p (x+c) := (quasiMeasurePreserving_add_left volume x).ae hp
  apply ae_iff.mpr
  change (volume : Measure ℝ) ((· * (y-x)) ⁻¹' {c | ¬ p (x+c)}) = 0
  rw [Real.volume_preimage_mul_right h, ae_iff.mp ha, mul_zero]

private theorem on_line {x y t : ℝ} (ht : t ∈ Ι (0 : ℝ) 1) :
    x + t * (y-x) ∈ uIcc x y := by
  rw [uIoc_of_le zero_le_one] at ht
  rcases le_total x y with h | h
  · rw [uIcc_of_le h]
    exact ⟨le_add_of_nonneg_right (mul_nonneg ht.1.le (sub_nonneg.mpr h)),
      by linarith only [mul_le_of_le_one_left (sub_nonneg.mpr h) ht.2]⟩
  · rw [uIcc_of_ge h]
    exact ⟨by linarith only [mul_le_of_le_one_left (sub_nonneg.mpr h) ht.2],
      add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.1.le (sub_nonpos.mpr h))⟩

/-- Pull the physical derivative back to the segment. The factor
(r)^(1/4) cancels the scale denominator in the marked derivative. -/
theorem MassSlope.reading {F : ℝ → ℝ} {r L α x y X Y e : ℝ}
    (h : MassSlope F r L α x y) (hr : 0 < r) (hL : 0 < L)
    (hx : |X - signedMean r F x| ≤ e/2) (hy : |Y - signedMean r F y| ≤ e/2) :
    Reading α e (L^(1/4:ℝ)*(y-x)) (Y-X) := by
  let c := fun t : ℝ => x + t*(y-x)
  let A := r^(1/4:ℝ)
  let J := (L/r)^(1/4:ℝ)
  have hA : 0 < A := Real.rpow_pos_of_pos hr _
  have hAJ : A * J = L^(1/4:ℝ) := by
    dsimp [A,J]
    rw [← Real.mul_rpow hr.le (div_nonneg hL.le hr.le),mul_div_cancel₀ _ hr.ne']
  let f := fun t => signedMean r F (c t)
  obtain ⟨K,hK⟩ := h.lip
  have hl : LipschitzWith (‖A‖₊ * (K * ‖y-x‖₊)) f := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    have hst := hK.dist_le_mul (c s) (c t)
    rw [Real.dist_eq,Real.dist_eq,show c s - c t = (s-t)*(y-x) by dsimp [c]; ring,
      abs_mul] at hst
    change dist (-A * F (c s)) (-A * F (c t)) ≤ _
    rw [Real.dist_eq,← mul_sub,abs_mul,abs_neg,Real.dist_eq,NNReal.coe_mul,
      NNReal.coe_mul,coe_nnnorm,coe_nnnorm,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hst (abs_nonneg A)).trans_eq (by ring)
  refine ⟨f,⟨hl.continuous,⟨_,hl.lipschitzOnWith⟩,?_⟩,?_⟩
  · by_cases he : y-x = 0
    · refine ⟨fun _ => 0,Eventually.of_forall fun t => ?_,Eventually.of_forall fun t _ => ?_⟩
      · simpa [f,c,he] using hasDerivAt_const t (signedMean r F x)
      · simp [he]
    obtain ⟨D,hd,hb⟩ := h.marked
    refine ⟨fun t => -A * (D (c t) * (y-x)),?_,?_⟩
    · filter_upwards [ae_line he hd] with t ht
      have hc : HasDerivAt c (y-x) t := by
        simpa [c] using (((hasDerivAt_id' t).mul_const (y-x)).const_add x)
      exact ((show HasDerivAt F (D (c t)) (c t) from ht).comp t hc).const_mul (-A)
    · filter_upwards [ae_line he hb] with t ht
      intro hi
      have hm : |-D (c t) - J| ≤ α * J := ht (on_line hi)
      rw [Real.norm_eq_abs,← hAJ,
        show -A*(D (c t)*(y-x)) - A*J*(y-x) = A*(-D (c t)-J)*(y-x) by ring,
        abs_mul,abs_mul,abs_of_pos hA,abs_mul,abs_of_pos (show 0 < A*J by
          rw [hAJ]; exact Real.rpow_pos_of_pos hL _)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hA.le)
        (abs_nonneg _)).trans_eq (by ring)
  · have hc₀ : c 0 = x := by simp [c]
    have hc₁ : c 1 = y := by dsimp [c]; ring
    dsimp only [f]
    rw [hc₀,hc₁,show Y-X-(signedMean r F y-signedMean r F x) =
      (Y-signedMean r F y)-(X-signedMean r F x) by ring]
    exact (abs_sub _ _).trans (by linarith only [hx,hy])


/-- The measured values may change under transport, alignment and
changes of scheme. Each endpoint allows a held path and its jumps. -/
structure MarkedSegment (F : ℝ → ℝ) (r L α e x y X Y : ℝ) : Prop where
  slope : MassSlope F r L α x y
  first : Secant.Chain (signedMean r F x) X 0 (e/4) (e/4)
  second : Secant.Chain (signedMean r F y) Y 0 (e/4) (e/4)

theorem MarkedSegment.reading {F : ℝ → ℝ} {r L α e x y X Y : ℝ}
    (h : MarkedSegment F r L α e x y X Y) (hr : 0 < r) (hL : 0 < L) :
    Reading α e (L^(1/4:ℝ)*(y-x)) (Y-X) := by
  apply h.slope.reading hr hL
  · rw [← Real.norm_eq_abs]
    exact h.first.held.trans_eq (by ring)
  · rw [← Real.norm_eq_abs]
    exact h.second.held.trans_eq (by ring)

/-- The reference choice of means and aligned masses is made for
the chart. The mean is evaluated at the indicated cutoff and matrix
on a line varying only the bare mass. -/
structure Directions where
  β : ℝ
  positive : 0 < β
  mean : ℕ → Cutoff → Modes.KineticMatrix → ℝ → ℝ
  align : Cutoff → ℝ → ℕ → ℝ

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)

def stored (i : Cutoff) (x : ℝ) (j : ℕ) := (q.record i x j).reading (q.M j)

/-- At the two radii use the displaced physical point at 2N. At the
terminal interface also measure directly at the true cutoff F, with
identity matrix and original coupling. -/
def TwoRadii (b : Directions) (i : Cutoff) (x : ℝ) (j : ℕ) (α e : ℝ) : Prop :=
  let p := q.point (j+1) (q.record i x (j+1))
  let m := b.align i x (j+1)
  let a := (q.plan i).base
  |m| ≤ q.L * Real.exp (2*scale (j+1)) ∧
  MarkedSegment (b.mean j p.i p.G) (b.β*scale j) (scale (j+1)) α e
    m p.c (q.stored i a j) (q.stored i x j) ∧
  MarkedSegment (b.mean (j+1) p.i p.G) (b.β*scale (j+1)) (scale (j+1)) α e
    m p.c (q.stored i a (j+1)) (q.stored i x (j+1)) ∧
  (j+1 = i.last →
    MarkedSegment (b.mean (j+1) i 1) (b.β*scale (j+1)) i.length α e
      a x (q.stored i a (j+1)) (q.stored i x (j+1)))

def measuredShift (i : Cutoff) (a : ℝ) (j : ℕ) : ℝ :=
  if j < i.last then
    q.stored i ((q.plan i).base + i.width*a) j - q.stored i (q.plan i).base j
  else a

theorem V_measured (i : Cutoff) (a : ℝ) (j : ℕ) :
    V (q.model φ W) i a j = q.measuredShift i a j := by
  simp only [V,measuredShift,parameter,Model.last,mul_zero,add_zero]
  rfl

theorem TwoRadii.step {q : Chart} {b : Directions} {i : Cutoff} {a C : ℝ} {j : ℕ}
    (h : q.TwoRadii b i ((q.plan i).base + i.width*a) j
      (C/7 * scale j ^ (-q.η)) (C/8 * Real.exp (-q.massRate * scale j)))
    (hj : j < i.last) (hC : 0 < C) (hα : C/7 * scale j ^ (-q.η) ≤ 1/2) :
    Step (q.model φ W) C i a j := by
  obtain ⟨_,hl,hu,hf⟩ := h
  have hn := scale_pos j
  have hs := scale_pos (j+1)
  have he : 0 ≤ C/8 * Real.exp (-q.massRate * scale j) := by positivity
  have h₁ := hl.reading (mul_pos b.positive hn) hs
  have h₂ := hu.reading (mul_pos b.positive hs) hs
  let x := (q.plan i).base + i.width*a
  let w := q.stored i x (j+1) - q.stored i (q.plan i).base (j+1)
  refine ⟨_,_,w,by positivity,hα,he,?_,?_,?_,?_⟩
  · change 7*(C/7 * scale j ^ (-q.η)) ≤ C * scale j ^ (-q.η)
    exact le_of_eq (by ring)
  · change 8*(C/8 * Real.exp (-q.massRate*scale j)) ≤ C * Real.exp (-q.massRate*scale j)
    exact le_of_eq (by ring)
  · rw [V_measured,measuredShift,if_pos hj]
    exact ⟨_,_,by simpa only [sub_self,abs_zero] using he,h₁,h₂⟩
  · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hk | hk
    · left
      refine ⟨hk,?_⟩
      rw [V_measured,measuredShift,if_pos hk]
    · right
      refine ⟨hk,?_⟩
      have hh := (hf hk).reading (mul_pos b.positive hs) i.length_pos
      have heq : i.length^(1/4:ℝ)*(x-(q.plan i).base) = a := by
        rw [← i.normalized]
        dsimp only [x]
        rw [add_sub_cancel_left,mul_div_cancel_left₀ _ i.width_pos.ne']
      rw [V_measured,measuredShift,if_neg (not_lt.mpr hk.ge),← heq]
      exact hh



/-- Continuation at the actual mass values. Only the marked derivatives
and held paths enter the scalar comparison. The cutoffs in the real-axis
transport agree with the vertices used for the law. -/
structure Continuation : Prop where
  rate : 0 < q.rate
  small : 20*q.rate ≤ 1
  massRate : 0 < q.massRate
  power : 0 < q.η
  shooting : ∃ b : MassBox φ, ∀ᶠ i in Cutoff.approach u,
    b.Initial i → Nonempty ((q.plan i).History b W i)
  lift : ∃ b : Directions, ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, (q.plan i).Ready →
      ∀ a : ℝ, |a| ≤ R →
        let x := (q.plan i).base + i.width*a
        x ∈ Set.Ioo (q.plan i).I.1 (q.plan i).I.2 →
        q.valid i x i.last ∧ ∀ l, j ≤ l → l < i.last →
          q.valid i x (l+1) → |q.measuredShift i a (l+1)| ≤ 2*R+1 →
          q.valid i x l ∧
          q.TwoRadii b i x l (C/7 * scale l ^ (-q.η))
            (C/8 * Real.exp (-q.massRate * scale l)) ∧
          RealAxis.Resets φ W (q.vertex φ W i x l) (q.vertex φ W i x (l+1))
            (scale l) C q.rate

variable {q φ W u}

theorem Continuation.path (h : q.Continuation φ W u) : q.Path φ W u := by
  obtain ⟨box,history⟩ := h.shooting
  refine ⟨h.rate,h.small,h.massRate,h.power,⟨box,?_⟩,?_⟩
  · filter_upwards [history] with i hi
    exact fun h0 => (hi h0).some.motion
  intro R hR
  obtain ⟨b,hb⟩ := h.lift
  obtain ⟨C,hC,hj⟩ := hb R hR
  refine ⟨C,hC,?_⟩
  have hp := ((tendsto_rpow_neg_atTop h.power).comp scale_tendsto).const_mul (C/7)
  simp only [Function.comp_def,mul_zero] at hp
  obtain ⟨k,hk⟩ := eventually_atTop.1
    (hp.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
  filter_upwards [hj,eventually_ge_atTop k] with j h₁ hjk
  filter_upwards [h₁,history,box.initial,box.faces W,Plan.corridor box W R]
    with i h₂ hi₀ hinit hface hc
  intro hs a ha
  let e := (hi₀ hinit).some
  obtain ⟨ht,hstep⟩ := h₂ (e.ready hface) a ha (hc _ e hs a ha)
  refine ⟨ht,?_⟩
  intro l hl hi hv hw
  rw [V_measured] at hw
  obtain ⟨hv',hs',hm⟩ := hstep l hl hi hv hw
  exact ⟨hv',hs'.step φ W hi hC (hk l (hjk.trans hl)).le,hm⟩

/-- Screened records supplied with the physical marked-mass data. -/
structure ContinuousScreen (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u ρ β : ℝ) where
  continuation : q.Continuation φ W u
  tests : q.ResidualStays φ W u
  speed : ρ ≤ q.rate
  C : ℝ
  large : 160000 ≤ C
  terminal : ∀ R : ℝ, 0 < R → ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R →
      Nonempty (TerminalSpectrum.Layers φ W i (parameter (q.model φ W) i b) (scale i.last) C β)
  recorded : ∀ R : ℝ, 0 < R → ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R → ∀ k ∈ Finset.Ico j i.last,
      let x := parameter (q.model φ W) i b
      q.valid i x k → Nonempty ((q.point k (q.record i x k)).Layers φ W C β)

def ContinuousScreen.screening {ρ β : ℝ} (h : q.ContinuousScreen φ W u ρ β) :
    q.Screening φ W u ρ β :=
  ⟨h.continuation.path,h.tests,h.speed,h.C,h.large,h.terminal,h.recorded⟩


end Critical.Trajectory.Chart
