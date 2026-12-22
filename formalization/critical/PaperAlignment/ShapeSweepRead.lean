import PaperAlignment.ShapeSweepSegment
import PaperAlignment.ShapeChordEnergy
import Critical.TransitFreezeSites

/-! The positional change of variables for the fixed measurement.
At the two ends of the interval only admissible secants are used. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep
open Trajectory
local instance sweepReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def input (L : ℝ) (z : Place) : Input := (-L,z.2,0)
def push (v : Body) : Input := (0,v,0)

theorem input_forward (z : Place) (v : Body) (s : ℝ) :
    input L (forward z v s) = input L z + s • push v := by
  simp [input,forward,push,Prod.smul_mk,Prod.mk_add_mk]

open Classical in
def see (F : ShapeGauges W φ ψ m D L) (z : Place) (f : Fourier → ℝ) :=
  if hz : z.1 ∈ Icc (0:ℝ) 1 then
    (F.pinned ⟨z.1,hz⟩).still L f (input L z) else 0

def tests (F : ShapeGauges W φ ψ m D L) (w : Place) (v : Body) (e : ℝ) : Prop :=
  ∀ (rₐ rᵦ : ℕ → Coord) (a : ℕ → Body) (θ : ℕ → ℝ),
    (∀ n, (F.pinned (rₐ n)).Room (-L,a n+θ n • v,0)) →
    (∀ n, (F.pinned (rᵦ n)).Room (-L,a n,0)) →
    (∀ n, 0 < θ n) →
    (∀ n, (rₐ n).val = (rᵦ n).val + θ n) →
    Tendsto θ atTop (𝓝 0) → Tendsto (fun n => (rᵦ n).val) atTop (𝓝 w.1) →
    Tendsto a atTop (𝓝 w.2) →
    ∀ f, Controlled L f → ∀ᶠ n in atTop, |(F.pinned (rᵦ n)).still L f (-L,a n,0) -
      (F.pinned (rₐ n)).still L f (-L,a n+θ n • v,0)| ≤ e*θ n

theorem passes_of_tests {w : Place} {v : Body}
    (hk : K ⊆ domain L) (hb : b ≤ 1)
    (hroom : ∀ z, ∀ h : z ∈ K, (F.pinned ⟨z.1,(hk h).1⟩).Room (input L z))
    (hnear : K ∈ 𝓝[{z : Place | z.1 ∈ Icc (0:ℝ) 1}] w)
    (hv : mobile L B w v) (hh : tests F w v e) :
    passes (L := L) K (see F) L B e b w := by
  refine ⟨hnear,v,hv,?_⟩
  intro z hz hzw d hd hd' f hf
  let y (n : ℕ) := forward (z n) v (d n)
  have hy : Tendsto y atTop (𝓝 w) := by
    have hu := hzw.add (hd'.smul (tendsto_const_nhds (x := ((1:ℝ),v))))
    simp only [zero_smul,add_zero] at hu
    refine hu.congr fun n => ?_
    exact Prod.ext (by simp [y,forward]) rfl
  have hr : ∀ᶠ n in atTop, (z n).1+d n ≤ b → y n ∈ K := by
    obtain ⟨U,hU,hUK⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnear
    filter_upwards [hy.eventually hU] with n hn hl
    exact hUK ⟨hn,add_nonneg (hk (hz n)).1.1 (hd n).le,hl.trans hb⟩
  classical
  by_contra hn
  obtain ⟨ρ,hρ,ht⟩ := extraction_of_frequently_atTop ((not_eventually.mp hn).and_eventually hr)
  have ha (n : ℕ) : y (ρ n) ∈ K := (ht n).2 (_root_.not_imp.mp (ht n).1).1
  let rₐ (n : ℕ) : Coord := ⟨_,(hk (ha n)).1⟩
  let rᵦ (n : ℕ) : Coord := ⟨_,(hk (hz (ρ n))).1⟩
  have ha' (n : ℕ) : (F.pinned (rₐ n)).Room (-L,(z (ρ n)).2+d (ρ n) • v,0) := by
    exact hroom _ (ha n)
  obtain ⟨n,hs⟩ := (hh rₐ rᵦ (fun j => (z (ρ j)).2) (d ∘ ρ) ha'
    (fun j => hroom _ (hz (ρ j))) (fun j => hd _) (fun _ => rfl)
    (hd'.comp hρ.tendsto_atTop) (hzw.fst_nhds.comp hρ.tendsto_atTop)
    (hzw.snd_nhds.comp hρ.tendsto_atTop) f hf).exists
  apply (_root_.not_imp.mp (ht n).1).2
  rw [see,see,dif_pos (hk (hz (ρ n))).1,dif_pos (hk (ha n)).1]
  exact hs

end Sweep
end Critical.Shape
