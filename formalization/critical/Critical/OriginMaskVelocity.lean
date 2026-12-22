import Critical.OriginMassPrior

/-! Mask differentiation along an arbitrary physical velocity,
including coupled variations of the cutoff scale. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originMaskVelocityInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

def weightAt (v : Input) (z : ℕ → Ω) :=
  max (‖v.2.1.2.2‖*s.reserve) ‖h.initialJet v s.surface z‖

theorem mask_velocity (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input) :
    ∀ᵐ z ∂ν₀, ∀ j < s.grid.k, h.good (j+1) z → ∀ x : UnitTorus,
      |h.maskRate j z v (h.jet v s.surface j z) x| ≤
        gateRate m switch_exists.choose * s.grid.t (j+1) *
          ((1+amplification m)^j * h.weightAt v z) := by
  let t (n : ℕ) := 1/((n:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu : Tendsto (fun n => w + t n • v) atTop (𝓝 w) :=
    by simpa using (ht.smul (tendsto_const_nhds (x := v))).const_add w
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hu.eventually hw)
  let θ (n : ℕ) := t (n+N)
  let a (n : ℕ) := w + θ n • v
  have ha (n : ℕ) : s.Room (a n) := hN _ (Nat.le_add_left N n)
  have hθ : Tendsto θ atTop (𝓝 0) := ht.comp (tendsto_add_atTop_nat N)
  have hn : ∀ᶠ n in atTop, θ n ≠ 0 := .of_forall fun n => by unfold θ t; positivity
  have ch : Chord θ a (fun _ => w) w v := Chord.directional _ hn hθ tendsto_const_nhds
  filter_upwards [h.raw_chord s.surface_coupled ha (fun _ => h) ch] with z hf
  intro j hj hz x
  let D := h.initialJet v s.surface z
  have cv := h.initial_chord ha (fun _ => h) ch hz.1 hf
  have cp : Chord θ (fun n => s.potentialAt 0 (a n) z) (fun _ => s.potentialAt 0 w z)
      (s.potentialAt 0 w z) D := by
    refine ⟨ch.ne,?_,tendsto_const_nhds,cv⟩
    have hh := (hθ.smul cv).add (tendsto_const_nhds (x := s.potentialAt 0 w z))
    rw [zero_smul,zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [hn] with n hn'
    rw [smul_inv_smul₀ hn',sub_add_cancel]
  have hh : h.good j z := ⟨hz.1,fun i hi => hz.2 i (Nat.lt_succ_of_lt hi)⟩
  have hc := velocity_chord h z ha (fun _ => h) ch cp hj.le hh.2
  have he := h.mask_derivative z ha (fun _ => h) ch hc hj (hz.2 j (Nat.lt_succ_self j)) x
  have hl := gateRate_nonneg m switch_exists.choose_spec.1.le
  refine he.trans (mul_le_mul_of_nonneg_left (max_le ?_ (h.growth z ha (fun _ => h)
    ch cp hj.le hh.2)) (mul_nonneg hl (s.grid.pos _).le))
  have hd : 0 ≤ h.weightAt v z := (norm_nonneg _).trans (le_max_right _ _)
  exact (le_max_left _ _).trans (le_mul_of_one_le_left hd
    (one_le_pow₀ (le_add_of_nonneg_right (amplification_nonneg m))))

open Shot

theorem mask_total (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input)
    {σ : ℝ} (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hs : 0 < σ) (hu : σ ≤ 1) (hπ : 2*Real.pi*σ ≤ 1) (ht : (h.contact hj.le hy).S = σ^2)
    (k : I) (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    let a := h.contact hj.le hy
    ∀ᵐ z ∂ν₀, h.good j z →
      ‖secondQuad (h.earlierJet j v z) (fun i => (waveAt a z i : H)) k‖ ≤
        h.totalBill σ j z * (σ^2*h.weightAt v z) := by
  intro a
  filter_upwards [h.mask_velocity hw v] with z hq
  intro hz
  rw [earlierJet,secondQuad_sum,totalBill,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl' => ?_)
  have hl := Finset.mem_range.mp hl'
  obtain ⟨p,he,hp⟩ := h.face_medium hj hy z hs ht
  have hd : 0 < 10*q.setup.δ := by have := q.setup.pos; positivity
  obtain ⟨hκ,hκ'⟩ := (Alarm.matrix_transfer hd (by unfold heatCost; positivity : 0 ≤ heatCost)).choose_spec
  have hv : p.Transfer σ (transferSlope q) := hκ' hs hu hπ h.cube p hp
  have hsym (i : I) (hi : squareSum (periodicFrequency 1 i) ≤ 128) : a.a.ω i ≤ 256 :=
    (h.cube.upper i).trans (by
      change 3/2*(1+squareSum (periodicFrequency 1 i)) ≤ 256
      linarith only [hi])
  have hr : Real.sqrt (s.grid.t (l+1)) ≤ σ := Real.sqrt_le_iff.mpr ⟨hs.le,
    (s.grid.increasing hl hj.le).trans ((s.grid.onArc hj.le hy).before.trans_eq ht)⟩
  let D := gateRate m switch_exists.choose * s.grid.t (l+1) *
    ((1+amplification m)^l * h.weightAt v z)
  have hD : 0 ≤ D := by
    have := gateRate_nonneg m switch_exists.choose_spec.1.le
    have := amplification_nonneg m
    have := s.grid.pos (l+1)
    have : 0 ≤ h.weightAt v z := (norm_nonneg _).trans (le_max_right _ _)
    unfold D
    positivity
  have hq' := hq l (hl.trans hj) ⟨hz.1,fun i hi => hz.2 i (hi.trans_le hl)⟩
  have hY : q.setup.M/s.grid.t (l+1)*
      (4*D*(20000*volumeGreen (10*q.setup.δ) (transferSlope q))^2*σ^6) =
      maskPrice m*(1+amplification m)^l*σ^4 * (σ^2*h.weightAt v z) := by
    have := s.grid.pos (l+1)
    unfold D maskPrice amplification
    field_simp
    ring
  refine (insertion_estimate a z (s.grid.pos (l+1)) s.rolling_good.2.1.1 hr hs hu hk ht
    hsym hd hκ hv he (s.grid.tiles l) (h.maskRate l z v (h.jet v s.surface l z))
    q.setup.nonneg hD hq' hY (h.alarmCell l) (h.silent l z v _)).trans_eq ?_
  rw [bill,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    by_cases hz' : z ∈ h.alarmCell l i <;> simp [hz']

end Room
end Gauge
end Critical.Shield.Method.Vary
