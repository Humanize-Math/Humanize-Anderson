import Critical.MeterFourthAtEdge
import Critical.MeterAvailable

/-! The two schedules at the integer have the same forcing and physical
matrix. Their scalar variances agree up to an exponential error. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance opticalCrossVarianceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 155000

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
open Reset (Available IncomingFacts)
open Alarm.Mass.Force
variable {C U : ℝ}

def BoundaryVariance (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N H : ℝ) : Prop :=
  ∀ {A M L : ℝ} (g : Gauge W φ m B A) (v : Gauge W φ m B M) {x : State},
    N ≤ A → M = (⌊A⌋₊:ℝ)+1 → M ≤ L → L ≤ 2*N →
    Trajectory.Body.Safe β J M x → Through (v.sample x) P (-β*L) R →
      |g.scanVar M x (-N/100)-v.scanVar M x (-N/100)| ≤ H

theorem boundary_variance (hb : 0 < B) (hβ : β ≤ 1/100000000)
    (hR : 40 ≤ R) (hU : 6*R ≤ U)
    (hv : ∀ᶠ M in atTop, Reset.Available W φ m B J U M)
    (h₄ : ∀ᶠ N in atTop, FourthAt W φ m B J (2*R) N C) :
    ∀ᶠ N in atTop, BoundaryVariance W φ m B J R N (Real.exp (-(β/240*N))) := by
  have hr : 0 < R := by linarith only [hR]
  obtain ⟨X,hX⟩ := eventually_atTop.mp (hv.and (Reset.variance_gap P q C))
  filter_upwards [Reset.incoming_of_available hr hU hv,h₄,eventually_ge_atTop X,
    eventually_gt_atTop (0:ℝ)] with N hin hfour hn hn'
  intro A M L g v x hA he hL hu hx hs
  have hl := (Nat.lt_floor_add_one A).le.trans_eq he.symm
  have hM := hA.trans hl
  have hy := mul_le_mul_of_nonpos_left hL (neg_nonpos.mpr q.beta.le)
  have ht : -N/100 ≤ -β*L := by
    linarith only [mul_le_mul_of_nonneg_left hu q.beta.le,
      mul_le_mul_of_nonneg_right hβ hn'.le,hn']
  have ht' := ht.trans hy
  have hcap : Through (v.sample x) P (-N/100) R :=
    fun i hi t ha hz => hs i hi t ha (hz.trans ht)
  have hcap' : Through (v.sample x) P (-β*L) (2*R) := by
    intro i hi t ha hz
    exact (hs i hi t ha hz).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hr]) (v.sample x).i.variance_pos.le)
  obtain ⟨d⟩ := Reset.left_approach g he hx hr (switch_prefix (g:=g) hin hA he hx hy hR hs le_rfl)
  have h₁ := fourth_incoming d hfour (fun _ hl => (hX _ (hn.trans hl)).1.actual) hb hβ hA hL hu
  have h₂ := hfour v v hM le_rfl rfl hL hu hx hcap'
  let i := g.grid.firstFace (-N/100)
  let j := (v.sample x).r.firstFace (-N/100)
  obtain ⟨hi,hi'⟩ := first_observation g hb hβ hA (hl.trans (hL.trans hu))
  obtain ⟨l,hl',hl''⟩ := v.time_face hb hβ hM (hL.trans hu) x
  obtain ⟨hj₀,hj',hsame⟩ := v.scan_agree (v:=v) le_rfl rfl hl' hl''
  have hj : j ≤ (v.sample x).r.k := hj₀.le
  have hff : Face (g.rolling M x) (-N/100) i := ⟨hi,hi'⟩
  have hff' : Face (v.sample x) (-N/100) j := ⟨hj,hj'⟩
  have hp := switch_prefix (g:=g) hin hA he hx ht' hR hcap hi
  obtain ⟨w⟩ := Reset.select g he (fun l h => (hX l (hn.trans (hA.trans h))).1) hx ht' hff
    (.inl (hp.strict hr hU))
  obtain ⟨hg,hv⟩ := hX M (hn.trans hM)
  have he' := hcap.near hr hU hff'
  have hh := (hg.reliable v hx).2 j hj he'.1
  obtain ⟨y,hy⟩ := Reset.rolling_solution g hx hl he.le hi hi'
  obtain ⟨z,hz⟩ := Reset.actual_on v hx hff'
  obtain ⟨_,ha,hb'⟩ := Reset.clocks g v x hl he.le
  have ha' := hg.localBounds v hx hff' hh he' z hz
  have hfee := hv (Reset.rolling_schedule g x hl he.le) (Reset.actual_schedule v x)
    ha hb' hi hj hy hz (w.paid_end hi) (Reset.paid_record (v.valid hx) hj hh)
    (w.managed hff y hy) (Reset.charge_rms hz.response ha'.1) h₁
  rw [scanVar,scanVar,hsame]
  rw [hsame] at h₂
  exact (hfee h₂).trans (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left hM (by have := q.beta; positivity))))

end Gauge
end Critical.Shield.Method.Vary
