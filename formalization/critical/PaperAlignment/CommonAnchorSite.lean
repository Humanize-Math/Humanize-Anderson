import PaperAlignment.SecantSite
import PaperAlignment.CommonAnchorVariance
import PaperAlignment.CommonSiteSolve

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonAnchorSiteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Reset LinearFlow LinearFlow.Meter
variable {c₀ : Contact (Space Ω) β}


open Reset.Comparison
variable {q' : Plan β} {m' : Method q'.setup}
variable {v' : Gauge W φ m' B M} {x' b : State}

theorem anchor_site (v : Gauge W φ m B M) (hb : 0 < B) (hβ : β ≤ 1/100000000)
    (hn : 65536 ≤ N) (hl : N ≤ M) (hu : M ≤ 2*N)
    (hx : Trajectory.Body.Safe β J M x)
    (ht : Through (v.sample x) P (-β*M) R) (hd : ∀ i j, |G x i j - G b i j| ≤ β/256) :
    ∃ (y : Contact (Space Ω) β) (i : ℕ) (p : Reference y),
      Face (v.sample x) (-N/100) i ∧ Solution (v.sample x) i (-N/100) y ∧
      StrictPrefix (v.sample x) P i (-N/100) (5*R+1) ∧ p.G = G b ∧
      v.frozenMatrix N (facePoint M x) b = p.G + matrix (p.modeAverage P p.G) ∧
      v.frozenVar N (facePoint M x) b = variance (p.measureAt p.G 0) (supply P) := by
  obtain ⟨j,hj,hj'⟩ := v.time_face hb hβ hl hu x
  have hh := v.site_shot hb hβ hl hu
  obtain ⟨y,i,hi,hy,ha,hf⟩ := site_solve (v:=v) hx le_rfl (Nat.lt_floor_add_one M).le
    rfl hh hj hj'
  have hk := site_kinetic_shift (site_kinetic hn hx hl) hβ hd
  let p := atState y hx.matrix hk ha hd
  refine ⟨y,i,p,hi,hy,?_,rfl,?_,?_⟩
  · have hy' : -N/100 ≤ -β*M := by
      linarith only [mul_le_mul_of_nonneg_right hβ v.pos.le,hu,hn]
    intro k h u hu' ht'
    exact (ht k (h.trans hi.bound) u hu' (ht'.trans hy')).trans_lt
      (mul_lt_mul_of_pos_right (by linarith only) (v.sample x).i.variance_pos)
  · have hm := site_matrix_at (P:=P) p hk rfl
    rw [hf,hy.time] at hm
    simpa only [facePoint,frozenMatrix,neg_neg] using hm
  have he := frozen_measured p hk rfl 0
  rw [hf,hy.time] at he
  simp only [facePoint,frozenVar,neg_neg,Frozen.measuredVar,he]

end Gauge
end Critical.Shield.Method.Vary
