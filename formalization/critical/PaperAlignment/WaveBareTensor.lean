import PaperAlignment.WaveBareTensorModes
import PaperAlignment.WaveResolution

/-! Transfer the directional estimate to the measured section of a wave.
Only completed arcs are used for the trust tests. -/
noncomputable section
namespace Critical.Shield.Method.Half
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology TwoLoop.Physical
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000

variable {β L B J A H : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {rates : Contact.Rates} {e : TailRange}

theorem wave_modes [StandardBorelSpace Ω] [Nonempty Ω]
    (hd : Tilt.Data W φ m L B J A rates e H) (d : Family m) :
    ∀ᶠ n in atTop, ∀ (a : Course (Space Ω) m), a.i.length = n →
      Domain W φ m L B J A a → ∀ j < a.r.k, -(2*β*n) ∈ a.r.arc j →
      ∀ i l, |diff (Projection.mode (supply P) (courseField a j (-(2*β*n)))) i l| ≤
        1/256 := by
  obtain ⟨T,ht⟩ := hd.seeds q.half
  obtain ⟨D,hd'⟩ := hd.bounds.trust
  filter_upwards [MeanPath.wave_flatness hd.peel d.half,eventually_ge_atTop T,
    Shield.fits q.half.setup m.half.width.B,eventually_ge_atTop D]
    with n he hn hf hu
  intro a ha hv j hj hy
  have hprior : priorSafe a P j := fun i hi => hd' a hv (hu.trans ha.ge) i (hi.trans hj)
  obtain ⟨hbc,M,N,p,r,h,_,principal,hm,hx,hG,rfl⟩ := hv
  have hlen : p.i.length = M := p.size.length
  have heq : M = n := hlen.symm.trans ha
  clear ha
  subst n
  have h' := (ht M hn p.i hlen.ge (by linarith only [hlen,p.i.length_pos]) p.size.strength).1
  obtain ⟨s⟩ := h'.grid_exists
  let a' := Alarm.physical W φ m.half (L+1) B M p.i p.c (p.i.y*Real.sqrt p.G.det/p.i.length - 1)
    (matrixCube_of_upper p.symm p.cube) h.good.2.1.1 s
  have ha' : AdmissibleRecord W φ q.half m.half L B J a' :=
    ⟨M,p,s,h',hf p.i hlen.ge,principal,by
      change β/2 ≤ 10*q.δ
      linarith only [hd.close,q.beta],hm,hx,hG,rfl⟩
  have hM : M ≤ 2*N := hlen.ge.trans h.high
  have htr := transfer (s₁ := s) hM hj hy hbc hprior hd.high
  have ht' : -(2*β*M) ∈ s.arc j := included r s hM hj hy
  have hb : 0 < β*M := mul_pos q.beta (p.i.length_pos.trans_eq hlen)
  have hj' : j < s.k := by
    refine lt_of_le_of_ne (common r s hM hj).1 ?_
    intro hjs
    have hu := ht'.1
    rw [hjs,Mesh.logPoint,min_self,s.stop,Real.sqrt_eq_rpow,← Real.exp_mul,Real.log_exp] at hu
    linarith only [hu,hb]
  have hw := he a' hlen ha' j hj' _ ht' (by linarith only [hb]) htr.1 htr.2
  rw [field (s₁ := s) (m := m) (W := W) (φ := φ) (hG := matrixCube_of_upper p.symm p.cube)
    (hn := h.good.2.1.1) (r₁ := r) (x := p.i.y*Real.sqrt p.G.det/p.i.length - 1) (c := p.c) hM hj]
  exact hw

end Critical.Shield.Method.Half

namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

namespace Trajectory.Chart
open FirstContact
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u : ℝ}

open Single Shield Waves Method

namespace WaveRow
variable {j : ℕ} (a : WaveRow φ W j u)
open TwoLoop.Physical

private theorem native_entry {f : PAM4D.Grid 4 → ℝ}
    (h : ∀ i l, |TwoLoop.Physical.diff f i l| ≤ 1/256) (i l : Fin 4) :
    |TwoLoop.Physical.matrix f i l| ≤ 1/128 := by
  have h₀ := h i l
  have h₁ := h i i
  have h₂ := h l l
  simp only [TwoLoop.Physical.matrix,Matrix.of_apply,Critical.Coordinates.extract]
  split
  · linarith only [h₁]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₀,abs_le.mp h₁,abs_le.mp h₂]

theorem native_tensor [StandardBorelSpace Ω] [Nonempty Ω] :
    ∀ᶠ k in atTop, ∀ {p : Record.Point (scale k) a.q.L}, ∀ w : a.Point k p,
      a.Active w → Modes.matrixCube (a.nativeTensor w) (1/64) := by
  obtain ⟨_,_,_,hd⟩ := a.survey
  filter_upwards [scale_tendsto.eventually (Half.wave_modes hd a.g),
    scale_tendsto.eventually (eventually_ge_atTop (16384:ℝ))] with k hk hn
  intro p w ha i l
  have hx := ha.2
  rw [w.hw] at hx
  have he := hk _ p.size.length w.band _ ha.1 hx
  have hu : |(a.nativeTensor w) i l - p.G i l| ≤ 1/128 := by
    rw [nativeTensor,Matrix.add_apply,add_sub_cancel_left,nativeField,w.hw]
    exact native_entry he i l
  have hc : 1/Real.sqrt (scale k) ≤ 1/128 :=
    one_div_le_one_div_of_le (by norm_num) (Real.le_sqrt_of_sq_le (by linarith only [hn]))
  exact (abs_sub_le _ (p.G i l) _).trans
    ((add_le_add hu ((w.cube i l).trans hc)).trans (by norm_num))

end WaveRow
end Trajectory.Chart
end Critical
