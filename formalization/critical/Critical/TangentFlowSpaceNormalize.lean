import Critical.TangentFlowSpaceArea


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceNormalizeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local instance ovSpaceNormalizeProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent.Even

theorem share_small (hs : 0 < s) (hu : s ≤ 1) (hr : 1 ≤ r)
    (ht : 0 ≤ R) : share s r R ≤ 2 := by
  have hp := zero_lt_one.trans_le hr
  rw [share,div_le_iff₀ (zero_lt_one.trans_le wireCost_large)]
  have he : Real.exp (-(2/r*(400*R/Real.sqrt s))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  unfold target
  linarith only [he,pow_le_one₀ hs.le hu (n:=20),wireCost_large]

/-- These are absolute bounds on the physical entry, without normalising by
    a possibly vanishing directional size. -/
structure Approximation (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (X : (ℕ → Ω) → ℂ) (p : Ends) (s r A : ℝ) : Prop where
  entry : Bound ν₀ 4 X (A/2)
  long : ∀ R ≥ r*Real.sqrt s/400, 2*R ≤ dist p.1 p.2 →
    Capped ν₀ 4 X (A * share s r R)
  keep : ∀ R ≥ r*Real.sqrt s/400, ∃ Y : (ℕ → Ω) → ℂ,
    Measurable[(rawInfo W (Metric.closedBall p.1 R)).space] Y ∧
    (∀ n : ℕ, MemLp Y n ν₀) ∧ Capped ν₀ 4 (X-Y) (A * share s r R / 4)

namespace Approximation
variable {X : (ℕ → Ω) → ℂ} {p : Ends}

theorem scaled {Z : (ℕ → Ω) → ℂ} (h : Bound ν₀ 4 X (A*B)) (ha : 0 ≤ A)
    (hb : 0 ≤ B) (he : Z =ᵐ[ν₀] (fun z => A⁻¹ • X z)) :
    eLpNorm Z 4 ν₀ ≤ ENNReal.ofReal B := by
  rw [eLpNorm_congr_ae he]
  have hu := h.scale A⁻¹
  have hh : ‖A⁻¹‖ * (A*B) ≤ B := by
    rw [Real.norm_of_nonneg (by positivity)]
    rcases eq_or_lt_of_le ha with h₀|hp
    · simpa only [← h₀,inv_zero,zero_mul] using hb
    rw [← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
  simpa only [Nat.cast_ofNat] using (hu.mono hh).upper

theorem localEntry (h : Approximation W X p s r A)
    (hs : 0 < s) (hu : s ≤ 1) (hr : 1 ≤ r) : LocalEntry W X p s r A := by
  have hx := h.entry
  have ha : 0 ≤ A := by linarith only [hx.pos]
  let X' := hx.measured.mk X
  have hX' : X =ᵐ[ν₀] X' := hx.measured.ae_eq_mk
  let Z := fun z => A⁻¹ • X' z
  have hZ : Z =ᵐ[ν₀] (fun z => A⁻¹ • X z) :=
    hX'.symm.mono fun _ hz => congrArg (A⁻¹ • ·) hz
  refine ⟨ha,Z,?_,⟨hx.measured.stronglyMeasurable_mk.measurable.const_smul _,?_,?_,?_⟩⟩
  · rcases eq_or_lt_of_le ha with h₀|hp
    · have he : X =ᵐ[ν₀] 0 := (eLpNorm_eq_zero_iff hx.measured (by norm_num :
          ((4 : ℕ) : ℝ≥0∞) ≠ 0)).mp (le_bot_iff.mp
          (by simpa only [← h₀,zero_div,ENNReal.ofReal_zero] using hx.upper))
      simpa only [← h₀,Complex.ofReal_zero,zero_mul] using he
    filter_upwards [hZ] with z hz
    rw [hz,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ hp.ne',
      Complex.ofReal_one,one_mul]
  · have hh : A/2 ≤ A*1 := by linarith only [ha]
    simpa only [ENNReal.ofReal_one] using scaled (hx.mono hh) ha zero_le_one hZ
  · intro R hR hd
    exact scaled ((h.long R hR hd).bound hx.measured) ha (share_pos _ _ _).le hZ
  intro R hR
  obtain ⟨Y,hy,hy',hk⟩ := h.keep R hR
  have hY : Measurable Y := hy.mono (rawInfo _ _).le le_rfl
  have hk' := hk.bound (hx.measured.sub hY.aestronglyMeasurable)
  have he : Bound ν₀ 4 Y (A*1) := by
    have hc : Capped ν₀ 4 Y (A/2 + A * share s r R / 4) :=
      hx.capped.split hk (by decide) <| .of_forall fun z => by
        simpa only [Pi.sub_apply,sub_sub_cancel] using norm_sub_le (X z) (X z-Y z)
    refine (hc.bound hY.aestronglyMeasurable).mono ?_
    have hr' := zero_le_one.trans hr
    linarith only [mul_le_mul_of_nonneg_left (share_small hs hu hr
      (le_trans (by positivity) hR)) ha]
  refine ⟨(fun z => A⁻¹ • Y z),?_,fun n => (hy' n).const_smul _,?_,?_⟩
  · letI : MeasurableSpace (ℕ → Ω) := (rawInfo W (Metric.closedBall p.1 R)).space
    exact hy.const_smul _
  · simpa only [ENNReal.ofReal_one] using scaled he ha zero_le_one
      (EventuallyEq.rfl : (fun z => A⁻¹ • Y z) =ᵐ[ν₀] _)
  have hp := (share_pos s r R).le
  refine scaled (hk'.mono (by linarith only [mul_nonneg ha hp])) ha hp ?_
  filter_upwards [hZ] with z hz
  simp only [Pi.sub_apply,hz,smul_sub]

end Approximation

end Warm

end Critical.Tangent.Cubic
