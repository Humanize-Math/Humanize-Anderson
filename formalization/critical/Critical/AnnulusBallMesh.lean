import Critical.AnnulusBallCrop
import Critical.TransitCloudPadded

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusBallMeshInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000
set_option synthInstance.maxHeartbeats 96000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable [StandardBorelSpace Ω] [Nonempty Ω]

def buffer (s : Gauge W φ m B A) :=
  max (Real.exp (-A) * φ.radius) (Real.sqrt (s.grid.t 1)*m.d.φ.radius)

theorem crop_seen (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) {rates : Contact.Rates} {e : TailRange}
    (h : PeelControl W φ q m 2 B J rates e)
    (hb : 0 < B) (d : Alarm.Family m)
    {H : ℝ} (hH : 0 ≤ H) (hc : Clipping W φ H B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) :
    ∃ κ > 0, ∀ᶠ A in atTop, ∀ (s : Gauge W φ m B A) {w : Input} {k : ℕ},
      k < s.grid.k → ObservedRecord W φ q m 2 B J rates (s.sample w.2.1) k →
      ∀ (g : s.Room w), -w.1 = A → s.buffer ≤ κ*Real.sqrt (s.grid.t (k+1)) →
      Crop W (s.grid.pos (k+1)) (g.mask k) κ A H := by
  obtain ⟨κ,hκ,h₁⟩ := h.raw_crop (by norm_num) hb d hH hc hT hh hk hK hk'
  refine ⟨κ,hκ,?_⟩
  filter_upwards [h₁] with A ha s w k hk ho g hg hp
  obtain ⟨r,hr,ht,hk',ho'⟩ := recorded_cloud s w ho
  let p := record s.pos w.2.1
  let G := matrixCube_of_upper p.symm p.cube
  have he : p.i.length = A := record_length _ _
  have hs : m.padding φ p.i r 0 ≤ κ*Real.sqrt (r.t (k+1)) := by
    have hu : p.i.ε = Real.exp (-p.i.length) := by
      rw [Real.exp_neg,show Real.exp p.i.length = 1/p.i.ε from Real.exp_log
        (one_div_pos.mpr p.i.positive),one_div,inv_inv]
    rw [padding,ht,hu,he]
    exact hp
  have hh' := ha G hr r k he (hk.trans_eq hk'.symm) ho' hs
  refine hh'.shift (congrFun ht (k+1)) ?_ hκ.le hH le_rfl
  exact funext fun z => coupled_mask s hr
    (congrArg (fun u : ℝ => (⌊u⌋₊:ℝ)) he) g hg r ht hk' z k

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem buffer_le (s : Gauge W φ m B A) {M : ℝ} (g : Gauge W φ m B M)
    (ha : A ≤ M) (he : s.grid.t 1 = g.grid.t 1) :
    g.buffer ≤ s.buffer := by
  unfold buffer
  rw [←he]
  exact max_le_max (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ha))
    φ.radius_nonneg) le_rfl

theorem crop_rolling (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    {H : ℝ} (hH : 0 ≤ H) (hc : Clipping W φ H B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ κ > 0, ∀ᶠ A in atTop,
    ∀ (s : Gauge W φ m B A) {w : Input} {y : ℝ} (_p : s.Shot y)
      (_g : Gauge W φ m B (-w.1)) (h : s.Room w),
      w ∈ Plate β J A → ⌊-w.1⌋₊ = ⌊A⌋₊ → y ≤ -β*(-w.1) → s.BeforeShot w y R →
      ∀ k < s.grid.firstFace y, s.buffer ≤ κ*Real.sqrt (s.grid.t (k+1)) →
        Crop W (s.grid.pos (k+1)) (h.mask k) κ A H := by
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨l,hpeel,hin⟩ := ((uniform_closed W φ m 2 (by norm_num) d hB hT).and
    (all_inward W φ m 2 (by norm_num) d hh hB hδ hu hT)).exists
  filter_upwards [hin] with R hr
  have hl := (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id).const_mul_atTop
    (by norm_num : (0:ℝ) < 2)
  filter_upwards [hl.eventually hr] with J hJ
  obtain ⟨e,he,_⟩ := hpeel (2*J)
  obtain ⟨κ,hκ,hp⟩ := crop_seen W φ m he hB d hH hc hT hh hK hk' hm
  refine ⟨κ,hκ,?_⟩
  obtain ⟨T,ht⟩ := eventually_atTop.mp (hJ.and hp)
  let V := 1 + Real.log (8*(2+1+B+1))/2
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (20*V/β)]
    with A ha h₀ s w y p g h hw hf hy hs
  have hv : V ≤ β*A/20 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 20),mul_comm V,mul_comm β]
    exact (div_le_iff₀ q.beta).mp h₀
  obtain ⟨hi,hc⟩ := ht _ (ha.trans hw.1)
  have he := hi _ (g.at_length _) (g.valid hw.2.2)
  intro k hk hb
  obtain ⟨hq,hk',ht'⟩ := same_faces s p g hf hy
  have hh : k < g.grid.k := hk.trans_le (hq.trans_le hk')
  have hs₀ : g.buffer ≤ κ*Real.sqrt (g.grid.t (k+1)) := by
    rw [←ht' _ hk]
    exact (s.buffer_le g hw.1 (ht' _ (by omega))).trans hb
  have hc' := hc g (w := w) hh ((h.passage p g hw hf hv hy hs he).2 k hk)
    (h.aligned g hf) rfl hs₀
  refine hc'.shift (ht' _ hk).symm ?_ hκ.le hH hw.1
  exact funext fun z => (h.aligned_mask (h.aligned g hf) hf
    (fun l hl => ht' l (hl.trans hk)) z).symm

end Gauge
end Critical.Shield.Method.Vary
