import Critical.AlarmMorrey
import Critical.AlarmMorreyRegular
import Critical.AlarmMatched

/-! No independent regularity estimates are required of the limiting
solution. The support geometry of the inserted charges, the weak
equation and the original physical realization suffice. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


structure Cloud where
  B : ℕ → Coordinates 4 → ℝ
  μ : ℝ
  pos : 0 < μ
  nonnegative : ∀ i, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), 0 ≤ B i x
  measurable : ∀ i, AEStronglyMeasurable (B i) volume
  count : ℕ
  centre : ℕ → Fin count → Coordinates 4
  cover : ∃ a b A : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ 0 < A ∧
    (∀ i x, ‖B i x‖ ≤ 2*((b*a^i)^2)⁻¹) ∧
    (∀ i x, B i x ≠ 0 → ∃ j, x ∈ Metric.closedBall (centre i j) (A*(b*a^i)))

namespace Cloud
variable (b : Cloud) {u : EuclideanRealL2}

def charge (u : EuclideanRealL2) (k : RareWeakPDETest) (j : ℕ) :=
  b.μ * (∫ x, k.value x * b.B j x * u x)

def Tested (u h f : EuclideanRealL2) {s : ℝ} (hs : 0 < s) : Prop :=
  ∀ k : RareWeakPDETest,
    ⟪k.negativeLaplacianAsLp,u⟫_ℝ + ⟪k.asLp,rareEuclideanCorrection hs u⟫_ℝ -
      (∫ x, h x*k.value x*u x) + (∑' i, b.charge u k i) = ⟪k.asLp,f⟫_ℝ

def cells {s : ℝ} {hs : 0 < s} (he : b.Tested u h f hs)
    {ω M : ℝ} (hω : 0 < ω) (ht : ω ≤ 1) (hm : 0 ≤ M)
    (hc : ∀ (y : Coordinates 4) {r : ℝ}, 0 < r →
      (∫ t in Metric.closedBall y r, (u t)^2) ≤ M*r^(2*ω)) : CellLimits u where
  B := b.B
  μ := b.μ
  pos := b.pos
  nonnegative := b.nonnegative
  measurable := b.measurable
  count := b.count
  centre := b.centre
  cover := b.cover
  morrey := ⟨ω,M,hω,hm,hc⟩
  regular := by
    obtain ⟨a,r,A,ha,ha',hr,hA,hsize,hcover⟩ := b.cover
    obtain ⟨hi,hj⟩ := rare_marked_L1_and_summability_of_morrey_covers u b.B b.centre
      ha ha' hr hA hω hm hc b.measurable hsize hcover
    let L := rareEuclideanCorrection hs
    let Q := rareSummedAddedPotential b.B
    let F := f-L u
    let H (x : Coordinates 4) := h x*u x-b.μ*(Q x*u x)
    have hH : Integrable H := ((Lp.memLp h).integrable_mul (Lp.memLp u)).sub
      ((integrable_rareSummedAddedPotential_mul b.B u hi hj).const_mul b.μ)
    have hh := hasWeakNegativeLaplacian4_of_marked_limit_tests u f L h (Lp.memLp h)
      b.B b.μ hi hj he
    refine Morrey.regular (u := u) (F := F) hH ?_ hω ht hm hc
    intro k
    rw [hh k]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub f (L u)] with x hx
    change (f x-(L u) x+h x*u x-b.μ*Q x*u x)*k.value x =
      ((f-L u:EuclideanRealL2) x + (h x*u x-b.μ*(Q x*u x)))*k.value x
    rw [hx,Pi.sub_apply]
    ring

end Cloud

namespace Series
variable (x : Series v z) (d : ℕ) (f : EuclideanRealL2)
    (a : TestingScale (windows v z)) (raw : Bool)

structure Observation (h : EuclideanRealL2) where
  cloud : Cloud
  potential : ∀ k, Tendsto (x.bulk d f a raw k) rareIteratedLimit
    (𝓝 (∫ y, h y*k.value y*(x.R d f) y))
  defect : ∀ k, Tendsto (x.loss d f a raw k) rareIteratedLimit (𝓝 0)
  changes : ∀ k i, Tendsto (x.cost d f a raw k i) rareIteratedLimit (𝓝 (cloud.charge (x.R d f) k i))
  bound : ∀ k, ∃ r : ℕ → ℝ, Summable r ∧
    ∀ᶠ p in rareIteratedLimit, ∀ i < p.1, ‖x.cost d f a raw k i p‖ ≤ r i

variable {x d f a raw}

private theorem finish_cloud {u w b c f : ℝ} {D L B V F E : ℕ × ℕ → ℝ}
    (hD : Tendsto D rareIteratedLimit (𝓝 u)) (hL : Tendsto L rareIteratedLimit (𝓝 w))
    (hB : Tendsto B rareIteratedLimit (𝓝 b)) (hV : Tendsto V rareIteratedLimit (𝓝 c))
    (hF : Tendsto F rareIteratedLimit (𝓝 f)) (hE : Tendsto E rareIteratedLimit (𝓝 0))
    (he : ∀ p, D p + L p = F p - B p + V p + E p) :
    u+w-c+b=f := by
  have ha := ((hF.sub hB).add hV).add hE
  have hh := tendsto_nhds_unique ((hD.add hL).congr' (.of_forall he)) ha
  linarith only [hh]

theorem Observation.tested (b : x.Observation d f a raw h)
    (hr : ∀ n, (v n).p.Origin W φ L B) (hg : Matrices v)
    {σ : ℝ} (hs : 0 < σ)
    (ht : Tendsto (fun n => ((x.track n).level d).s/(v n).time) atTop (𝓝 σ)) :
    b.cloud.Tested (x.R d f) h f hs := by
  intro k
  refine finish_cloud (x.test_kinetic hg a d f k) (x.test_correction hg a d f k hs ht)
    (dominated_cells (b.changes k) (b.bound k)) (b.potential k) (a.forcing k f) (b.defect k) ?_
  intro p
  exact (x.track p.2).test d p.1 f raw (hr p.2) (a.test k p)

theorem Observation.measured (b : x.Observation d f a raw h)
    (hr : ∀ n, (v n).p.Origin W φ L B) (hl : Tendsto (length v) atTop atTop)
    (hg : Matrices v) {σ : ℝ} (hs : 0 < σ)
    (ht : Tendsto (fun n => ((x.track n).level d).s/(v n).time) atTop (𝓝 σ)) :
    x.Measured d f h := by
  obtain ⟨ω,M,hω,hu,hM,hc,_⟩ := x.morrey_uniform hr hl d f
  let c := b.cloud.cells (b.tested hr hg hs ht) hω (by linarith only [hu]) hM (fun y _ => hc y _)
  have he : x.Contributions d f a raw h :=
    ⟨c,b.potential,b.defect,b.changes,b.bound⟩
  exact ⟨id,strictMono_id,a,raw,⟨he⟩⟩

end Series
end Critical.Shield.Alarm

