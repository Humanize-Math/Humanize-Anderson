import PaperAlignment.ShapeHighHeat

/-! Selection and subsequences retain all profile labels. In particular
the raw test at each selected time still uses that time's input. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighProjectionN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

open Classical

def vary_family (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (χ : ℕ → UnitTorusMollifier) (v : ℕ → Look Ω m) (f g : ℕ → Endpoint) (n : ℕ) :=
  if (v n).Late then heatFamily P v f g n else vary_rawFamily W χ v f g n

def vary_Admits (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (χ : ℕ → UnitTorusMollifier) (v : ℕ → Look Ω m) (V : ℝ) :=
  ∀ f g : ℕ → Endpoint, Laplace (supply P) (fun n => (v n).N) V
    (fun j => Endpoint.target (f j) (g j)) (vary_family W χ v f g)

theorem vary_subsequence {ψ : UnitTorusMollifier} (hχ : OnSegment χ φ ψ)
    (h : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop) (hm : MovingProbes m) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      ∀ σ : ℕ → ℕ, StrictMono σ → vary_Admits W (χ ∘ ρ ∘ σ) (v ∘ ρ ∘ σ) (budget rates) := by
  by_cases hh : ∃ᶠ n in atTop, ¬ (v n).Late
  · obtain ⟨ρ,hρ,hr⟩ := extraction_of_frequently_atTop hh
    refine ⟨ρ,hρ,?_⟩
    intro σ hσ f g
    have he : vary_family W (χ ∘ ρ ∘ σ) (v ∘ ρ ∘ σ) f g = vary_rawFamily W (χ ∘ ρ ∘ σ) (v ∘ ρ ∘ σ) f g := by
      funext n
      exact if_neg (hr (σ n))
    rw [he]
    exact vary_raw_laplace (fun n => h _) (hN.comp (hρ.comp hσ).tendsto_atTop) f g
  have hh' : ∀ᶠ n in atTop, (v n).Late := by simpa only [not_not] using not_frequently.mp hh
  obtain ⟨C,H,hC,hH,hd⟩ := vary_ready (e := e) (K := K) W φ ψ m L B J rates hm
  have he : ∀ᶠ n in atTop, Ready P (v n) rates C H := by
    filter_upwards [hN.eventually hd,hh'] with n hn hl
    obtain ⟨t,ht,he⟩ := hχ n
    have hv := h n
    rw [he] at hv
    exact hn ht rfl hv hl
  obtain ⟨τ,hτ,ht⟩ := extraction_of_frequently_atTop he.frequently
  obtain ⟨A,_,ξ,hξ,ha⟩ := isCompact_Icc.tendsto_subseq (fun n => (ht n).compact)
  let ρ := τ ∘ ξ
  have hρ : StrictMono ρ := hτ.comp hξ
  refine ⟨ρ,hρ,?_⟩
  intro σ hσ f g
  have he' : vary_family W (χ ∘ ρ ∘ σ) (v ∘ ρ ∘ σ) f g = heatFamily P (v ∘ ρ ∘ σ) f g := by
    funext n
    exact if_pos (ht (ξ (σ n))).late
  rw [he']
  exact vary_heat_laplace (χ := χ ∘ ρ ∘ σ) (fun n => h _) (hN.comp (hρ.comp hσ).tendsto_atTop) hm hC hH
    (fun n => ht _) (ha.comp hσ.tendsto_atTop) f g

def vary_Identifies (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (χ : ℕ → UnitTorusMollifier) (v : ℕ → Look Ω m) (price V : ℝ) :=
  ∃ (f g : ℕ → Endpoint) (bad : ℕ → ℕ → Set (Space Ω)),
    (∀ i, ∃ d > price, ∀ᶠ n in atTop, supply P (bad i n) ≤
      ENNReal.ofReal (Real.exp (-d*(v n).N))) ∧
    ∀ (θ : ℕ → ℕ) (ω : ℕ → Space Ω) (h : EuclideanRealL2), StrictMono θ →
      ‖h‖ ≤ Real.sqrt (2*price*V) → ‖h‖ ≤ 1/2*Real.sqrt sobolevSq →
      (∀ i, Tendsto (fun n => vary_family W χ v f g (θ n) (ω n) i) atTop
        (𝓝 ⟪Endpoint.target (f i) (g i),h⟫_ℝ)) →
      (∀ i, ∀ᶠ n in atTop, ω n ∉ bad i (θ n)) →
      (∀ᶠ n in atTop, ω n ∉ (v (θ n)).alarms) →
      ∀ R, Limits (v ∘ θ) ω R → Frozen (v ∘ θ) ω h R

end PointCut.Look

end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighLagN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

variable {ω : ℕ → Space Ω} {R : Point.High.Inverse} {d : ℕ} {h : EuclideanRealL2}


structure Voyage (v : ℕ → Look Ω m)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (χ : ℕ → UnitTorusMollifier) (L B J : ℝ) (rates : Contact.Rates)
    (e : TailRange) (K : ℝ) where
  valid : ∀ n, (v n).Valid W (χ n) L B J rates e K
  large : Tendsto (fun n => (v n).N) atTop atTop
  positive : ∀ n, 2 ≤ (v n).j
  long : Tendsto (fun n => (v n).j) atTop atTop
  start : ℝ
  pos : start ∈ Icc (1/4) 1
  limit : Tendsto (fun n => (v n).phase) atTop (𝓝 start)

theorem voyage (hv : ∀ n, (v n).Valid W (χ n) L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Nonempty (Voyage (v ∘ ρ) W (χ ∘ ρ) L B J rates e K) := by
  obtain ⟨σ,hσ,hs⟩ := extraction_of_frequently_atTop (hj.eventually_ge_atTop 2).frequently
  obtain ⟨c,hc,τ,hτ,ht⟩ := isCompact_Icc.tendsto_subseq
    (fun n => (hv (σ n)).phase_mem (le_trans (by decide : 1 ≤ (2:ℕ)) (hs n)))
  have hh := (hσ.comp hτ).tendsto_atTop
  exact ⟨σ ∘ τ,hσ.comp hτ,⟨⟨fun n => hv _,hN.comp hh,fun n => hs _,hj.comp hh,c,hc,ht⟩⟩⟩

namespace Voyage
variable (a : Voyage v W χ L B J rates e K)

def sub {θ : ℕ → ℕ} (ht : StrictMono θ) : Voyage (v ∘ θ) W (χ ∘ θ) L B J rates e K :=
  ⟨fun n => a.valid (θ n),a.large.comp ht.tendsto_atTop,fun n => a.positive (θ n),
    a.long.comp ht.tendsto_atTop,a.start,a.pos,a.limit.comp ht.tendsto_atTop⟩

def depth (d : ℕ) := a.start/(1+q.setup.g)^d

theorem depth_pos (d : ℕ) : 0 < a.depth d :=
  div_pos ((by norm_num : (0:ℝ) < 1/4).trans_le a.pos.1)
    (pow_pos (add_pos zero_lt_one q.setup.ratio) _)

theorem depth_zero : Tendsto a.depth atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < 1+q.setup.g by linarith only [q.setup.ratio]))

theorem ratio (d : ℕ) :
    Tendsto (fun n => (v n).pastTime d / radiusTime (v n).x) atTop (𝓝 (a.depth d)) :=
  (a.limit.div_const _).congr' ((a.long.eventually_ge_atTop (d+2)).mono
    fun n hn => ((a.valid n).back hn).symm)

def testing (ω : ℕ → Space Ω) : TestingScale (fun n => (v n).window (ω n)) where
  period := vary_period a.valid a.large ω
  α := 1/8
  nonnegative := by norm_num
  τ p := (v p.2).pastTime p.1
  positive _ := Mesh.pos _ _
  small := tendsto_rareIteratedLimit_of_fixed_limits a.ratio a.depth_zero

end Voyage
end PointCut.Look
end Critical.Shield.Method
end
