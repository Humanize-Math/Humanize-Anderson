import PaperAlignment.ShapeSweepPrepared
import PaperAlignment.ShapeReadInitial
import PaperAlignment.ShapeSolveTangent
import PaperAlignment.ShapeSweepProof

/-! Synchronize the parameter choices for the four estimates before taking
the large-cutoff limit. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep
open Trajectory
local instance sweepJoinFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {L : ℝ} {hL : 0 < L}

variable {base : Frame} {x z : Place} {C e b s : ℝ} {K : Set Place}

open RealAxis Shield Shield.Method Shield.Method.Vary
variable {β N B D : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {F : ShapeGauges W φ ψ m D L}
local notation "Input" => ℝ × Body × Body
local notation "Coord" => Set.Icc (0:ℝ) 1

variable {ν : Law} {J R H δ u t : ℝ} {i : ℕ → Cutoff}
variable [StandardBorelSpace Ω] [Nonempty Ω]
open ShapeGauges Tangent.Match TwoLoop.Return.FinitePart

open Alarm MeanPath


def jobs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ C in atTop, ∀ᶠ K in atTop,
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ᶠ M in atTop,
    Schedule W φ ψ m .moved B J R C K τ M 0 0 ∧
    Schedule W φ ψ m .drift B J R C K τ M 0 0 ∧
    Schedule W φ ψ m .jump B J R C K τ M 0 0 ∧
    ∃ c M', 0 < c ∧ Schedule W φ ψ m .rows B J R C K τ M c M'

theorem combined (hb : 0 < B) (hJ : 0 < J) (hd : 0 < δ)
    (d : Family m) (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hp : ∀ᶠ R in atTop, ∀ᶠ L in atTop, ∃ F : ShapeGauges W φ ψ m B L,
      prepared F J R ν δ) (hw : jobs W φ ψ m B J) : uniformData φ ψ W ν := by
  have hg : ∀ᶠ L in atTop, Nonempty (ShapeGauges W φ ψ m B L) := by
    obtain ⟨R,hR⟩ := hp.exists
    filter_upwards [hR] with L ⟨F,_⟩
    exact ⟨F⟩
  have ht := solve_tangent W φ ψ m hb d FixedMass.talenti_sharp_sobolev_four hh hδ hu hg hJ
  unfold jobs at hw
  obtain ⟨R,hF,hsol,hR⟩ := (hp.and (ht.and hw)).exists
  obtain ⟨C,hC,hinit,hC₁,hC₂⟩ :=
    (hR.and ((initial_rows W φ ψ m d.profiles B J hu).and
      ((eventually_ge_atTop (1:ℝ)).and (eventually_ge_atTop Tangent.Reading.charge)))).exists
  obtain ⟨K,hK,hi,hpos⟩ := (hC.and (hinit.and (eventually_ge_atTop 0))).exists
  obtain ⟨τ,hτ,ht₀,ht₁⟩ := (hK.and ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100000000))))).exists
  obtain ⟨M,⟨hm,hg',hj,c,M',hc,hr⟩,hM⟩ := (hτ.and (eventually_gt_atTop 0)).exists
  have hv := hsol hC₁ hC₂ hpos ht₀ (le_of_lt ht₁) hM hc (hi τ M) hm hg' hj hr
  refine ⟨β,q,m,B,C,K,J,R,δ,hu,hC₁,hpos,hd,?_⟩
  filter_upwards [hF,hv] with L ⟨F,hf⟩ hs
  refine ⟨F,?_⟩
  intro z hz hG hcl hl
  obtain ⟨hf₁,hf₂⟩ := hf z hz hG hcl hl
  exact ⟨hz.1,hf₁,hs hf₁ hf₂⟩

end Sweep
end Critical.Shape
