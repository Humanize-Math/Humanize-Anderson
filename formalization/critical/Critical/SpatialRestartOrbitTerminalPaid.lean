import Critical.SpatialRestartOrbitTerminalBeam
import Critical.SpatialRestartOrbitTerminalFee
import Critical.TransitArcGreenAbsorb
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory Set Filter Even Even.Pieces
open scoped ENNReal ProbabilityTheory Classical
open PAM4D FixedMass Metric Cylindrical.Channel Cylindrical.Local
open scoped FixedMass
local instance orbitTerminalPaidFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 770000
set_option synthInstance.maxHeartbeats 100000

variable {Ω : Type} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a b U c B g κ M N θ Q : ℝ} {S : Set Ω}
    {l n L : ℕ} [NeZero n] {r : Regions UnitTorus μ} {H : Set Ω} {x : UnitTorus}
    {G : Ω → (Directions l) →L[ℝ] ℝ} {Y Z : Cell n → Ω → ℝ}
    {F : Ω → (Directions l) →L[ℝ] UnitTorusOperator} {v : View n N θ}
    {E : Cell n → Directions l} {P : Cell n → Ω → Directions l}
local notation "R₁" => 256*(1+|M|)*Real.log N/(n:ℝ)
local notation "δ₀" => g/N^10

local notation "Q₀" => allowance N θ
local notation "σ₀" => (volume : Measure UnitTorus)
local notation "c₁" => 256*(1+|M|)

omit [StandardBorelSpace Ω] in
theorem Checks.spin_price {H R m ε d₀ A : ℝ} {Y Z : UnitTorus → Cell n → Ω → ℝ}
    {T : UnitTorus → Cell n → Ω → Directions l}
    {I : UnitTorus → Cell n → Directions l}
    {X : UnitTorus → Ω → Directions l} {D : Ω → UnitTorusOperator}
    {p : UnitTorus × UnitTorus} {hm : 4*L ≤ n}
    (hc : Checks r (c₁) R g d₀ m ε c hm v p Y Z I T D F S)
    (hθ : 0 ≤ θ) (hn : 1 ≤ N) (hg : 0 < g) (hM : 1 ≤ M)
    (hw : Clearance N θ (c₁) n L)
    (hk : colours (depth N (c₁))^2 ≤ Q₀)
    (hd : g/4 ≤ |d₀|) (hR : 0 ≤ R) (hR' : R ≤ 2*(H/9))
    (hP : ∀ᵐ t ∂σ₀, ∃ (κ B : ℝ) (hκ : 0 < κ),
      decayPrice (div_pos hκ (by norm_num : (0:ℝ) < 128)) ≤ N ∧
      24 ≤ κ*M ∧ 0 ≤ B ∧ B ≤ N/16 ∧ B ≤ Q₀ ∧
      ∃ s : Set Ω, MeasurableSet s ∧ μ.real s ≤ Real.exp (-256*((A+62)*N)) ∧
        ∀ᵐ z ∂μ, z ∉ s → v.Pattern t M g κ B (F z))
    (hs : ∀ (u : UnitTorus) k, L/(n:ℝ) ≤ dist u (u + displacement n (L:=L) k))
    (ht : ∀ t i, StronglyMeasurable[r.info (closedBall (tile t i) (R₁))] (T t i))
    (hI : ∀ t i a, Supported (I t i a) (closedBall (tile t i) ((R₁)/16)))
    (hT : ∀ t, ∀ᵐ z ∂μ, ∀ i a, Supported ((c • T t i z) a) (closedBall (tile t i) ((R₁)/16)))
    (hU : ∀ z, ‖(v.greenForm p).comp (F z)‖ ≤ Real.exp ((A+18)*N))
    (hX : ∀ t, Bound μ 256 (X t) (Real.exp (36*N)*(H/9)))
    (hF : StronglyMeasurable F) (hstep : ∀ t, StronglyMeasurable (X t))
    (he : ∀ t, X t =ᵐ[μ] schedule hm Y Z I T d₀ c t) :
    ∀ᵐ t ∂σ₀, ∀ j : Cell n, dist p.1 (tile t j) < (1/(n:ℝ))/2 →
        Bound μ 128 (fun z => (1/(n:ℝ))^6*(v.kernel (F z (X t z)) p).re) H := by
  have hw' : R₁ ≤ (depth N (c₁):ℝ)/(n:ℝ) :=
    (le_mul_of_one_le_left hw.width.le (show (1:ℝ) ≤ 2 by norm_num)).trans hw.distance
  have hl₀ : 1 ≤ Q₀ := le_trans (by norm_num : (1:ℝ) ≤ 4096) hw.large
  filter_upwards [hP,hc.spin_fee hw hR hd hg hs ht] with t hp₀ ht'
  intro j hp
  obtain ⟨κ,B,hκ,hc₁,hq,hB,hN,hQ,s,hS,hδ,hpatt⟩ := hp₀
  obtain ⟨hu',hfee⟩ := ht'
  have hwhirl : X t =ᵐ[μ] whirl hm (fun j z => c*Y t j z) (Z t) (I t)
      (fun j z => c • T t j z) d₀ := by
    filter_upwards [he t] with z hz
    exact hz.trans (whirl_scale hm (Y t) (Z t) (I t) (T t) d₀ c z).symm
  have hme : StronglyMeasurable (fun z => F z (X t z)) :=
    (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable (hF.prodMk (hstep t))
  have hbound := green_spin (v:=v) (l:=l) (N:=N) (θ:=θ)
    (M:=M) (x:=t) (F:=F) (E:=I t) (P:=fun j z => c • T t j z)
    (Y:=fun j z => c*Y t j z) (Z:=Z t)
    hm d₀ j hu' hw.width.le (hI t) (hT t) hκ hn hg
    hc₁ hB hN hM hq p hp hpatt hS hδ (Real.exp_pos _).le hU
    ((aperture_card hw').trans hk) hl₀ hfee (X t) (hX t)
    ((v.greenForm p).continuous.comp_stronglyMeasurable hme).measurable hwhirl
  exact hbound.mono ((green_absorb hn le_rfl hθ hg hQ hR hR' A).trans_eq (by ring))

end Critical.Tangent.FreeSum
