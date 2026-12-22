import Critical.TangentQuarticThreshold
import Critical.TangentQuarticPeaks
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance slotQuarticActualFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance slotQuarticActualProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}




open Reset Method.MeanPath Deep
variable {e : TailRange} {rates : Contact.Rates}

theorem small_flags (h : PeelControl W₀ φ q m L B J rates e)
    (prof : m.Profiles) (hl : 0 ≤ L+1) (hb : 0 < B) :
    SmallFlags W₀ φ m L B J (rates.height φ β J) := by
  intro σ hσ hu
  obtain ⟨A,C,c,hA,hC,hc,hmodel⟩ := represented W₀ φ m prof L B
  refine ⟨c*σ/4,by positivity,?_⟩
  intro o ho
  filter_upwards [quiet_cell (J:=J) W₀ φ m o hσ prof hl hb,hmodel,
    narrow_threshold hC hc hσ hu o ho,rare_peaks h hσ,poly_inv hc (4*C) 1,
    eventually_ge_atTop A,eventually_ge_atTop (10:ℝ)] with M hmask hm hn hp he ha hM
  have hh : 1 ≤ M := hA.trans ha
  have hM' := zero_lt_one.trans_le hh
  have hp' : 1/M^11+1/M^11 ≤ 1/M^10 := by
    rw [←add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show M^11 = M*M^10 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hc' : C*Real.exp (-(c*M)) ≤ crossing M σ/4 := by
    rw [neg_mul,pow_one] at he
    linarith only [he,crossing_lower hh hσ]
  have hw' : 2*(M+M^2) ≤ M^8 := by
    calc
      _ ≤ M^3 := by nlinarith only [hM,mul_le_mul_of_nonneg_right hM (sq_nonneg M),sq_nonneg (M-1)]
      _ ≤ _ := pow_le_pow_right₀ hh (by decide)
  intro a j t hma h₀ hf hs hu₀ i hi
  have hw := step_pos t i
  have hv := (scales h₀).1.trans hma
  obtain ⟨l,hl',hlw,hpad,Y,hY,hf',he'⟩ := hm hv h₀ hf hi
  have ham : A ≤ M^8 := ha.trans (le_self_pow₀ hh (by decide))
  refine ⟨⟨l,hl',hpad.trans (mul_le_mul_of_nonneg_right ham hw.le)⟩,?_⟩
  intro x
  obtain ⟨U,hU,hpU,hsU⟩ := hmask hma h₀ hf.bound hs hi x
  by_cases hx : ∃ y, Frozen a (lastAt a.r j (stepRadius t i^2)) (stepRadius t i) y
  · obtain ⟨E,hreads,hgets,hgives⟩ := peak_cut hA (by positivity : 0 < M^2)
      hw (by unfold crossing; positivity : 0 < crossing M σ) ha hc' hY hf' hl' hlw hpad x W₀
      (a := a)
    have hE := hreads.mono (mul_le_mul_of_nonneg_right hw' hw.le)
    refine ⟨U ∪ E,(hU.both hE).1,?_,?_⟩
    · obtain ⟨y,hy⟩ := hx
      have hy' : (supply P).real E ≤ 1/M^11 := by
        refine (measureReal_mono ?_).trans (hp hma h₀ hf hs hu₀ hi y hy x)
        intro z hz
        simp only [Set.mem_setOf_eq,he' y hy z]
        exact hgives z hz
      exact (measureReal_union_le _ _).trans ((add_le_add hpU hy').trans hp')
    intro z hz u hu'
    refine ⟨hsU z (fun h => hz (.inl h)) u hu',?_⟩
    intro y hy p v
    rw [he' y hy z]
    exact le_of_not_gt fun hbad => hz (.inr (hgets z (hn hw (hY.size _) x u hu' p v hbad)))
  exact ⟨U,hU,hpU.trans ((le_add_of_nonneg_right (by positivity)).trans hp'),
    fun z hz u hu' => ⟨hsU z hz u hu',fun y hy => (hx ⟨y,hy⟩).elim⟩⟩

/-- Uniform local fourth-power averages on all mesh stages before the stop. -/
theorem concentrated (h : PeelControl W₀ φ q m L B J rates e)
    (prof : m.Profiles) (hl : 0 ≤ L+1) (hb : 0 < B) (ζ₀ : Depth) :
    Concentrated ζ₀ W₀ φ m L B J (rates.height φ β J) :=
  SmallFlags.concentrated (small_flags h prof hl hb) ζ₀


end Critical.Shield.Spatial.Quartic
