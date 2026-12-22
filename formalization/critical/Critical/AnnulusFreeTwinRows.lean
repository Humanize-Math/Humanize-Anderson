import Critical.AnnulusFreePairedPrice
import Critical.AnnulusFreeRecall

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory PAM4D FixedMass Metric Even Even.Pieces
open scoped ENNReal FixedMass
local instance whirlKernelPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

variable {Ω : Type} [m : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} [NeZero n] {x : UnitTorus}
    {r : Regions UnitTorus μ} {X : Ω → ℝ} {a κ U V R T ε : ℝ} {F G : Cell n → Ω → ℝ}

def refreshed (r : Regions UnitTorus μ) (x y : UnitTorus) (h : ∀ s, r.info s ≤ m) :=
  Twin.law μ (h (ball x (dist x y/3)))

structure TwinRows (r : Regions UnitTorus μ) (x : UnitTorus) (F : Cell n → Ω → ℝ)
    (κ U R : ℝ) : Prop where
  size : ∀ i, Bound μ 2 (F i) U
  window : ∀ (h : ∀ s, r.info s ≤ m) (i j : Cell n),
    Bound (refreshed r (tile x i) (tile x j) h) 2
      (fun z => F i z.1 - F i z.2)
      (U * Real.exp (-κ * separation x i j) + R)

def TwinBudget (r : Regions UnitTorus μ) (x : UnitTorus) (F G : Cell n → Ω → ℝ)
    (ε : ℝ) : Prop :=
  ∃ (κ : ℝ) (hκ : 0 < κ) (U V R T : ℝ),
    (3*U*V)*decayPrice hκ + (n:ℝ)^4*(R*V+(U+U)*T) ≤ ε ∧
    TwinRows r x F κ U R ∧ TwinRows r x G κ V T

omit [StandardBorelSpace Ω] [IsProbabilityMeasure μ] in
private theorem rms_price (h : Bound μ 2 X a) : rms μ X ≤ a := by
  simpa only [rms,Nat.cast_ofNat] using ENNReal.toReal_le_of_le_ofReal h.pos h.upper

theorem TwinBudget.test (p : TwinBudget r x F G ε) (hr : ∀ s, r.info s ≤ m) :
    PairTest r x F G ε := by
  obtain ⟨κ,hκ,U,V,R,T,hp,hF,hG⟩ := p
  have hu := (hF.size 0).pos
  have hv := (hG.size 0).pos
  refine ⟨fun i => ?_,fun j => ?_,κ,hκ,3*U*V,R*V+(U+U)*T,by positivity,hp,?_⟩
  · simpa only [Nat.cast_ofNat] using (hF.size i).mem
  · simpa only [Nat.cast_ofNat] using (hG.size j).mem
  intro i j
  let W := recentre μ (F i)
  let Y := shortProjection r (tile x i) (tile x j) W
  let Z := shortProjection r (tile x j) (tile x i) (G j)
  have hc : Bound μ 2 W (U+U) :=
    (hF.size i).sub (.constant ((hF.size i).mean (by decide))) (by decide)
  have hy : Bound μ 2 Y (U+U) := Twin.saved hc (by decide) (hr _)
  have hf : Bound μ 2 (W - Y) (U * Real.exp (-κ * separation x i j) + R) := by
    refine Twin.residual (X:=W) (hm:=hr _) ?_ (by decide) (hc.integral (by decide))
    simpa only [W,recentre,sub_sub_sub_cancel_right] using hF.window hr i j
  have hg : Bound μ 2 (G j - Z) (V * Real.exp (-κ * separation x j i) + T) :=
    Twin.residual (hG.window hr j i) (by decide) ((hG.size j).integral (by decide))
  have hs : separation x j i = separation x i j := by
    unfold separation
    rw [dist_comm]
  rw [hs] at hg
  refine (add_le_add (mul_le_mul (rms_price hf) (rms_price (hG.size j))
      ENNReal.toReal_nonneg hf.pos)
    (mul_le_mul (rms_price hy) (rms_price hg) ENNReal.toReal_nonneg hy.pos)).trans_eq ?_
  ring

end Critical.Tangent.FreeSum
