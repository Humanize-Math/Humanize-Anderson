import Critical.MeterFourthAtEdge
import Critical.MeterPlaneLeft
import Critical.MeterPlaneCompare

/-! The two schedules at the integer have the same forcing and physical
matrix. Their individual Fourier means agree up to an exponential error. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance opticalCrossModeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def BoundaryMode (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N H : ℝ) (k : Grid 4) : Prop :=
  ∀ {A M L : ℝ} (g : Gauge W φ m B A) (v : Gauge W φ m B M) {x : State},
    N ≤ A → M = (⌊A⌋₊:ℝ)+1 → M ≤ L → L ≤ 2*N →
    Trajectory.Body.Safe β J M x → Through (v.sample x) P (-β*L) R →
      |g.scanMean M x (-N/100) k-v.scanMean M x (-N/100) k| ≤ H

theorem boundary_mode (k : Grid 4) (hb : 0 < B) (hβ : β ≤ 1/100000000)
    (hR : 40 ≤ R) (hU' : 12*R ≤ U)
    (hv : ∀ᶠ M in atTop, Reset.Available W φ m B J U M)
    (hsc : Shield.Spatial.ScarceAt W φ m 2 B J U) :
    ∀ᶠ N in atTop, BoundaryMode W φ m B J R N (4*Real.exp (-(β*N)/60)) k := by
  have hr : 0 < R := by linarith only [hR]
  have hU : 6*R ≤ U := by linarith only [hr,hU']
  obtain ⟨X,hX⟩ := eventually_atTop.mp (hv.and ((Reset.plane_estimate k hsc hv).and (Reset.plane_gap P q)))
  filter_upwards [Reset.incoming_of_available hr hU hv,Reset.plane_small k,eventually_ge_atTop X,
    eventually_gt_atTop (0:ℝ)] with N hin hsmall hn hn'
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
  obtain ⟨d⟩ := Reset.left_approach g he hx hr (switch_prefix (g:=g) hin hA he hx hy hR hs le_rfl)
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
  obtain ⟨hg,hz',hv⟩ := hX M (hn.trans hM)
  have he' := hcap.near hr hU hff'
  have hh := (hg.reliable v hx).2 j hj he'.1
  obtain ⟨y,hy⟩ := Reset.rolling_solution g hx hl he.le hi hi'
  obtain ⟨z,hz⟩ := Reset.actual_on v hx hff'
  obtain ⟨_,ha,hb'⟩ := Reset.clocks g v x hl he.le
  have hs' : Reset.StrictPrefix (v.sample x) P j (-N/100) U :=
    fun l hu t ha ht => (hcap l (hu.trans hj) t ha ht).trans_lt
      (mul_lt_mul_of_pos_right (by linarith only [hr,hU]) (v.sample x).i.variance_pos)
  have ha' := hz' v hx hff' hs' z hz
  have hd := d.plane (k:=k) (fun _ hl => (hX _ (hn.trans (hA.trans hl))).2.1)
    (fun _ hl => (hX _ (hn.trans (hA.trans hl))).1.actual) hr hU' ht ht' hff hy
  have hfee := hv (Reset.rolling_schedule g x hl he.le) (Reset.actual_schedule v x)
    ha hb' hi hj hy hz (w.paid_end hi) (Reset.paid_record (v.valid hx) hj hh)
    hsmall hd (Reset.charge_rms (z.plane_bound k) ha')
  unfold scanMean
  rw [hsame]
  exact hfee.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left hM q.beta.le))
      (by norm_num))) (by norm_num))

end Gauge
end Critical.Shield.Method.Vary
