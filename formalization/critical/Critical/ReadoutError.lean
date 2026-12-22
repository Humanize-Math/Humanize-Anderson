import Critical.ReadoutBudget

/-!
# Error decay of the mass readout

Track both damping extrapolations in physical units. A comparison of
size d² exp(-ηN) in d units costs d⁴ exp(-ηN) in physical units. The
constant-mode normalization consumes exactly those four powers of d.
The estimates apply before constructing an Evaluation.
-/

noncomputable section
namespace Critical.Readout
open Filter Topology MeasureTheory
set_option maxHeartbeats 650000

variable {data : ℕ → Data} {c : ℝ}

/-- The only restrictions on the exponents used in the error estimate.
The original choices t = τ_b and (n-1)ι > 8β have room to spare. -/
structure Rates (u : Budget data c) where
  B : ℝ
  t : ℝ
  η : ℝ
  nonneg : 0 ≤ B
  lift : 0 < η
  returnMargin : 8*u.β < t/2
  order : 2*u.β < ((u.n:ℝ)-1)*u.ι

namespace Rates
variable {u : Budget data c} (r : Rates u)

def margin := min r.η (min (((u.n:ℝ)-1)*u.ι-2*u.β) (r.t/2-8*u.β))
def rate := r.margin/2

theorem margin_pos : 0 < r.margin :=
  lt_min r.lift (lt_min (sub_pos.mpr r.order) (sub_pos.mpr r.returnMargin))

theorem rate_pos : 0 < r.rate := half_pos r.margin_pos

private theorem lift_ge : r.margin ≤ r.η := min_le_left _ _
private theorem order_ge : r.margin ≤ ((u.n:ℝ)-1)*u.ι-2*u.β :=
  (min_le_right _ _).trans (min_le_left _ _)
private theorem return_ge : r.margin ≤ r.t/2-8*u.β :=
  (min_le_right _ _).trans (min_le_right _ _)

variable {Ω : Type*} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}
  {Z : ℕ → Ω → Operator} {a : ℝ}

/-- Bounds at one pair of endpoints. Each variable is an actual field of
the damping comparison or of the coupling of the real inverse. -/
structure At (j : ℕ) (q : DampedPair (data j) ν Z a) (bad : Set Ω) (δ V : ℝ) : Prop where
  contract : ‖(data j).P‖ ≤ 1
  scalar : q.h ≤ Real.exp ((2*u.β-2*u.ι)*scale j)
  aux : 0 ≤ q.auxBound ∧ q.auxBound ≤ r.B * Real.exp ((u.ι-2*u.β)*scale j)
  final : 0 ≤ q.finalBound ∧ q.finalBound ≤ r.B * Real.exp ((-2*u.β)*scale j)
  compare : q.τ ≤ r.B * Real.exp ((-4*u.β-r.η)*scale j)
  good : δ ≤ r.B * Real.exp ((-2*r.t)*scale j)
  probability : (ν : Measure Ω).real bad ≤ r.B * Real.exp ((-r.t/2)*scale j)
  inverse : V ≤ r.B * Real.exp ((u.ι-2*u.β)*scale j)

/-- Keep track of exponents without imposing signs on signed errors. -/
private structure Bound (N x C s : ℝ) : Prop where
  nonneg : 0 ≤ C
  le : x ≤ C * Real.exp (s*N)

namespace Bound
variable {N x y C D s t : ℝ}

private theorem const (N : ℝ) (hx : 0 ≤ x) : Bound N x x 0 :=
  ⟨hx,by simp⟩

private theorem widen (h : Bound N x C s) (hN : 0 ≤ N) (hst : s ≤ t) :
    Bound N x C t :=
  ⟨h.nonneg,h.le.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst hN)) h.nonneg)⟩

private theorem add (h : Bound N x C s) (k : Bound N y D s) : Bound N (x+y) (C+D) s :=
  ⟨add_nonneg h.nonneg k.nonneg, by rw [add_mul]; exact add_le_add h.le k.le⟩

private theorem mul (h : Bound N x C s) (k : Bound N y D t) (hx : 0 ≤ x) :
    Bound N (x*y) (C*D) (s+t) := by
  refine ⟨mul_nonneg h.nonneg k.nonneg,?_⟩
  have hd := k.nonneg
  refine (mul_le_mul_of_nonneg_left k.le hx).trans
    ((mul_le_mul_of_nonneg_right h.le (by positivity)).trans_eq ?_)
  rw [add_mul,Real.exp_add]
  ring

private theorem pow (h : Bound N x C s) (hx : 0 ≤ x) (n : ℕ) :
    Bound N (x^n) (C^n) ((n:ℝ)*s) := by
  refine ⟨pow_nonneg h.nonneg n,(pow_le_pow_left₀ hx h.le n).trans_eq ?_⟩
  rw [mul_pow,mul_assoc,Real.exp_nat_mul]

end Bound

private def nodeCost (n : ℕ) (B : ℝ) := (n.factorial:ℝ)*B*B^n

private theorem interpolation {N x B α γ : ℝ} {T : Operator} (hx : 0 ≤ x)
    (hb : Bound N x B α) (hT : ‖T‖ ≤ Real.exp (γ*N)) (n : ℕ) :
    Bound N (interpolationCost n T x) (nodeCost n B) (α+(n:ℝ)*(γ+α)) := by
  have ht : Bound N ‖T‖ 1 γ := ⟨zero_le_one,by simpa using hT⟩
  have hp := (ht.mul hb (norm_nonneg _)).pow (mul_nonneg (norm_nonneg _) hx) n
  have hf := (Bound.const N (Nat.cast_nonneg (α := ℝ) n.factorial)).mul hb (by positivity)
  simpa only [interpolationCost,nodeCost,one_mul,zero_add] using hf.mul hp (by positivity)

theorem scalarStep_norm {h : ℝ} (hh : 0 ≤ h) : ‖scalarStep h‖ ≤ h := by
  rw [scalarStep,norm_neg]
  refine (norm_smul_le (h : ℂ) (Complex.I • (1 : Operator))).trans ?_
  rw [Complex.norm_real,Real.norm_of_nonneg hh]
  refine mul_le_of_le_one_right hh ((norm_smul_le Complex.I (1 : Operator)).trans ?_)
  rw [Complex.norm_I,one_mul]
  exact ContinuousLinearMap.norm_id_le

theorem localStep_norm {p : Data} (ht : ‖p.P‖ ≤ 1) : ‖localStep p‖ ≤ p.m := by
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ht).trans ?_)
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ht).trans ?_)
  exact scalarStep_norm p.mpos.le


def pairCoeff : ℝ :=
  let v := nodeCost u.n r.B
  4 * (weightSum u.n * (v + weightSum u.n * r.B + v) + v)

def returnCoeff : ℝ :=
  let Q := u.H+(u.n:ℝ)+1
  4 * (weightSum u.n * (Real.exp 1*Q^4*r.B + r.B*(Real.exp 1*(1+Q^2)+r.B)))

variable {j : ℕ} {q : DampedPair (data j) ν Z a} {bad : Set Ω} {δ V : ℝ}

private theorem weight_nonneg (n : ℕ) : 0 ≤ weightSum n :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem kernel_bound (hp : Parameters (data j) u.n u.H u.b u.β u.ι (scale j)) :
    Bound (scale j) (((data j).K⁻¹)^2) 4 (4*u.β) :=
  ⟨by norm_num, (hp.normalization (u.positive.trans u.damping).le (scale_pos j).le).1⟩

/-- Auxiliary steps cost d² z^(n-1). The final extrapolation at the
gapped endpoint costs d² z^n. Neither uses the undamped real inverse at r. -/
theorem extrapolation (hp : Parameters (data j) u.n u.H u.b u.β u.ι (scale j))
    (h : r.At j q bad δ V) :
    q.error ≤ r.pairCoeff * Real.exp (-r.margin * scale j) := by
  have hN := (scale_pos j).le
  have ha : Bound (scale j) q.auxBound r.B (u.ι-2*u.β) := ⟨r.nonneg,h.aux.2⟩
  have hf : Bound (scale j) q.finalBound r.B (-2*u.β) := ⟨r.nonneg,h.final.2⟩
  have hc : Bound (scale j) q.τ r.B (-4*u.β-r.η) := ⟨r.nonneg,h.compare⟩
  have hm : ‖localStep (data j)‖ ≤ Real.exp ((2*u.β-u.ι)*scale j) := by
    refine (localStep_norm h.contract).trans_eq ?_
    rw [hp.step,← Real.exp_nat_mul,← Real.exp_sub]
    push_cast
    ring_nf
  have H := interpolation h.aux.1 ha ((scalarStep_norm q.hpos.le).trans h.scalar) u.n
  have F := interpolation h.final.1 hf hm u.n
  have W := Bound.const (scale j) (weight_nonneg u.n)
  have U := H.widen hN (t := -r.margin-4*u.β) (by linarith only [r.order_ge])
  have L := F.widen hN (t := -r.margin-4*u.β) (by linarith only [r.order_ge,u.positive])
  have M := (W.mul hc (weight_nonneg _)).widen hN (t := -r.margin-4*u.β)
    (by linarith only [r.lift_ge])
  have D := W.mul ((U.add M).add U) (weight_nonneg _)
  rw [zero_add] at D
  have T := (kernel_bound hp).mul (D.add L) (sq_nonneg _)
  rw [show 4*u.β+(-r.margin-4*u.β) = -r.margin by ring] at T
  simpa only [DampedPair.error,hp.order,pairCoeff] using T.le


/-- The good event is charged at the Lipschitz cost, and its complement
at the sum of the two uniform bounds. -/
theorem real_return (hp : Parameters (data j) u.n u.H u.b u.β u.ι (scale j))
    (h : r.At j q bad δ V) :
    ((data j).K⁻¹)^2 * (weightSum (data j).n *
      ((data j).sampleLip * δ + (ν : Measure Ω).real bad * ((data j).sampleBound + V))) ≤
        r.returnCoeff * Real.exp (-r.margin * scale j) := by
  have hN := (scale_pos j).le
  have hi := u.positive
  have hβ := hi.trans u.damping
  obtain ⟨hs,hl⟩ := hp.samples (hβ.trans u.intermediate).le hi.le hN
  let Q := u.H+(u.n:ℝ)+1
  have L : Bound (scale j) (data j).sampleLip (Real.exp 1*Q^4) (4*u.ι) :=
    ⟨by positivity,hl⟩
  have S : Bound (scale j) (data j).sampleBound (Real.exp 1*(1+Q^2)) (3*u.ι-2*u.β) :=
    ⟨by positivity,hs⟩
  have D : Bound (scale j) δ r.B (-2*r.t) := ⟨r.nonneg,h.good⟩
  have P : Bound (scale j) ((ν : Measure Ω).real bad) r.B (-r.t/2) :=
    ⟨r.nonneg,h.probability⟩
  have Z' : Bound (scale j) V r.B (u.ι-2*u.β) := ⟨r.nonneg,h.inverse⟩
  have U := Z'.widen hN (t := 3*u.ι-2*u.β) (by linarith only [hi])
  have G := (L.mul D (by unfold Data.sampleLip; positivity)).widen hN
    (t := -r.margin-4*u.β) (by linarith only [r.return_ge,r.returnMargin,u.damping,hβ])
  have E := (P.mul (S.add U) measureReal_nonneg).widen hN
    (t := -r.margin-4*u.β) (by linarith only [r.return_ge,u.damping,hβ])
  have W := Bound.const (scale j) (weight_nonneg u.n)
  have J := W.mul (G.add E) (weight_nonneg _)
  rw [zero_add] at J
  have T := (kernel_bound hp).mul J (sq_nonneg _)
  rw [show 4*u.β+(-r.margin-4*u.β) = -r.margin by ring] at T
  simpa only [hp.order,returnCoeff,Q] using T.le

theorem pointwise (hp : Parameters (data j) u.n u.H u.b u.β u.ι (scale j))
    (h : r.At j q bad δ V) :
    gain (data j).b (data j).K * (weightSum (data j).n *
      ((data j).sampleLip * δ + (ν : Measure Ω).real bad * ((data j).sampleBound + V))) +
      |-((data j).b^(1/4:ℝ))| * q.error ≤
    (r.returnCoeff+r.pairCoeff) * (u.β*scale j)^(1/4:ℝ) * Real.exp (-r.margin*scale j) := by
  have hβ := u.positive.trans u.damping
  have hN := scale_pos j
  have h₀ : 0 ≤ (u.β*scale j)^(1/4:ℝ) := by positivity
  rw [gain,abs_mul,abs_of_nonneg (sq_nonneg ((data j).K⁻¹)),hp.time,abs_neg,abs_of_nonneg h₀,
    mul_assoc ((u.β*scale j)^(1/4:ℝ)),← mul_add]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (r.real_return hp h) (r.extrapolation hp h)) h₀).trans_eq (by ring)

/-- Uniform in the inner cutoff and in the choice of a coupling.
The remaining exponent absorbs the quarter power and all fixed constants. -/
theorem eventually (Ω : Type*) [MeasurableSpace Ω] :
    ∀ᶠ j in atTop, ∀ {ν : ProbabilityMeasure Ω} {Z : ℕ → Ω → Operator} {a : ℝ}
      {q : DampedPair (data j) ν Z a} {bad : Set Ω} {δ V : ℝ},
      r.At j q bad δ V →
      gain (data j).b (data j).K * (weightSum (data j).n *
        ((data j).sampleLip * δ + (ν : Measure Ω).real bad * ((data j).sampleBound + V))) +
        |-((data j).b^(1/4:ℝ))| * q.error ≤ Real.exp (-r.rate*scale j) := by
  have hβ := (u.positive.trans u.damping).le
  have hm : -r.margin < -r.rate := by unfold rate; linarith only [r.margin_pos]
  filter_upwards [u.physical,absorb_quarter hβ hm (r.returnCoeff+r.pairCoeff)]
    with j hp he
  intro ν Z a q bad δ V h
  exact (r.pointwise hp h).trans he

end Rates
end Critical.Readout
