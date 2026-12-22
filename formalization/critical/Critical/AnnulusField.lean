import Critical.AnnulusStrong

noncomputable section
namespace Critical.Tangent
open Topology Filter MeasureTheory ProbabilityTheory Set PAM4D TopologicalSpace
open FixedMass Critical.Shield.Method.Vary Critical.Shield.Method.Vary.Lens.Annular
open scoped FixedMass NNReal InnerProductSpace
local instance annularFieldInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 310000

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N B : Ω → ℝ} {h : H} {V : Ω → H} {D : Ω → H →L[ℝ] ℝ}
local notation "γ" => gaussianReal 0 1




namespace Region
open Readout
variable {v R : Ω → Operator} {L : Ω → H →L[ℝ] Operator}
    {s : Region μ Y N V} {K : ℝ} {t : ℝ}

def compressed (R : Ω → Operator) (L : Ω → H →L[ℝ] Operator) (z : Ω) :=
  (Gauge.Shot.MotionData.sandwich (R z)).comp (L z)


/-- First variations of the potential are only tested on vectors.
This allows the field itself to have nonsmooth clipping thresholds. -/
structure Line (s : Region μ Y N V) (v : Ω → Operator) (L : Ω → H →L[ℝ] Operator)
    (h : H) where
  line : s.α → ℝ → Operator
  ae : ∀ᵐ a ∂s.ν, ∀ᵐ t : ℝ, line a t = v (s.sample (a,t))
  lip : ∀ᵐ a ∂s.ν, ∃ K : ℝ≥0, LipschitzWith K (line a)
  partialD : ∀ᵐ a ∂s.ν, ∀ᵐ t : ℝ, ∀ u, HasDerivAt
    (fun r => line a r u) (L (s.sample (a,t)) h u) t

def Line.moves (l : s.Line v L h) (c : Elliptic v R K) :
    s.Moves R (compressed R L) h where
  line a t := green c.a c.L (l.line a t)
  ae := by
    filter_upwards [l.ae] with a ha
    filter_upwards [ha] with t ht
    rw [ht,c.val]
  lip := by
    filter_upwards [l.ae,l.lip] with a ha hl
    exact ⟨_,c.green_lipschitz (z:=fun u => s.sample (a,u)) hl.choose_spec ha⟩
  partialD := by
    filter_upwards [l.ae,l.lip,l.partialD] with a ha hl hd
    filter_upwards [ha,hd] with u hu hd
    exact c.green_jet (z:=fun r => s.sample (a,r)) (t:=u) (T:=L (s.sample (a,u)) h)
      hl.choose_spec hu hd

/-- A fresh Gaussian block is realized through its action on the
potential. Only vector derivatives are taken along the circular path. -/
structure Arc (s : Region μ Y N V) (v : Ω → Operator) (L : Ω → H →L[ℝ] Operator)
    (t : ℝ) where
  ξ : s.α × s.X → Operator
  square : Integrable (fun p => ‖ξ p‖^2) (s.ν.prod s.ρ)
  gaussian : ∀ᵐ a ∂s.ν, ∀ ℓ : Operator →L[ℝ] ℝ, ∀ᵐ x ∂s.ρ,
    s.W.evaluate (((ℓ.comp (L (s.sample (a,t)))).comp s.includeLocal).adjoint 1) x = ℓ (ξ (a,x))
  path : ∀ᵐ p ∂s.ν.prod s.ρ, ∃ f : ℝ → Operator,
    f 0 = v (s.sample (p.1,t)) ∧ f Turn.stop = v (s.sample ((s.r.mix Turn.stop p).1,t)) ∧
    (∃ K : ℝ≥0, LipschitzWith K f) ∧
    ∀ᵐ u : ℝ, f u = v (s.sample ((s.r.mix u p).1,t)) ∧
      ∀ e, HasDerivAt (fun r => f r e) (-(ξ (s.r.mix u p)) e) u

namespace Arc
variable (l : s.Arc v L t)

def charge (R : Ω → Operator) (p : s.α × s.X) :=
  Gauge.Shot.MotionData.sandwich (R (s.sample (p.1,t))) (l.ξ p)

def flow (c : Elliptic v R K) (hm : StronglyMeasurable (l.charge R)) :
    s.Flow R (compressed R L) t where
  ξ := l.charge R
  measurable := hm
  square := by
    refine (l.square.const_mul ((K^2)^2)).mono' ((hm.norm.pow 2).aestronglyMeasurable) ?_
    filter_upwards with p
    have hu := c.upper (s.sample (p.1,t))
    have hh : ‖l.charge R p‖ ≤ K^2*‖l.ξ p‖ :=
      ((Gauge.Shot.MotionData.sandwich _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((Gauge.Shot.MotionData.sandwich_bound _).trans
          (pow_le_pow_left₀ (norm_nonneg _) hu 2)) (norm_nonneg _))
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hh 2
  gaussian := by
    filter_upwards [l.gaussian] with a ha
    intro ℓ
    exact ha (ℓ.comp (Gauge.Shot.MotionData.sandwich (R (s.sample (a,t)))))
  path := by
    filter_upwards [l.path] with p hp
    obtain ⟨f,h₀,h₁,⟨D,hd⟩,he⟩ := hp
    let z := fun u => s.sample ((s.r.mix u p).1,t)
    have hh : ∀ᵐ u : ℝ, f u = v (z u) := he.mono fun _ hr => hr.1
    have hl := c.green_lipschitz hd hh
    refine ⟨fun u => green c.a c.L (f u),by simp only [h₀,c.val],by simp only [h₁,c.val],
      hl.continuous,⟨_,hl.lipschitzOnWith⟩,?_⟩
    filter_upwards [he] with u hu
    refine ⟨by rw [hu.1,c.val],?_⟩
    have hf := c.green_jet (z:=z) (t:=u) (T:= -l.ξ (s.r.mix u p)) hd hu.1 hu.2
    rw [map_neg] at hf
    exact hf

end Arc
end Region
end Critical.Tangent
