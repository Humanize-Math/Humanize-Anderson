import PaperAlignment.WaveResolution
import PaperAlignment.SinglePost

/-! All positive integral moments, at the same section at which the
clock was evaluated. This includes either copy of an interior mesh tie. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance waveInteriorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source


local instance waveInteriorSpace : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

open Scan Force
variable {i : ℕ} {l D A K : ℝ}


variable {H : ℝ}

theorem survey_entries (h : Tilt.Data W φ m L B J A rates e H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ {a : Course (Space Ω) m},
      a.i.length = n → a.i.length = a.N → Half.Domain W φ m L B J A a →
      ∀ {l}, l < a.r.k → ∀ {t}, t ∈ a.r.arc l →
        Entry (supply P) (courseField a l t) t n C := by
  let e' : TailRange := ⟨e.f,min e.z 1,e.c,e.strength,lt_min e.top zero_lt_one,e.rate⟩
  obtain ⟨K₀,C,hK,hC,hp⟩ := prior_entries W φ m L B J e' (min_le_right _ _)
  have he := Half.range h.peel h.seeds h.close h.high
  refine ⟨C,hC,?_⟩
  filter_upwards [hp,h.last,he.estimates K₀ hK,
    (tendsto_roughThreshold_atTop_zero e'.f 4).eventually (ge_mem_nhds e'.top)]
    with n hp' hl he' hz
  intro a ha hN hh l hlt t ht
  subst n
  have ho := hh.admissible hN h.close
  have hprior := (hl rfl hh).1
  have hi : priorSafe a P l := fun j hj => hprior j (hj.trans hlt)
  have hh' := (he' a rfl hh l hlt hi t ht).2
  exact hp' rfl ho hz hlt hi ht le_rfl (fun z hz => hh' z ⟨hz.1,hz.2.trans (min_le_left _ _)⟩)

end PointCut
end Critical.Shield.Method

noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

namespace Trajectory.Chart
open FirstContact
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u ρ : ℝ} {q : Chart} {ν : ℝ → Law}

open Single Shield

open Waves

open Method

namespace WaveRow
open Reset Reset.Comparison
variable {j : ℕ} (a : WaveRow φ W j u)

open ProbabilityTheory TwoLoop.Physical

variable {k : ℕ} {p : Record.Point (scale k) a.q.L}



theorem interior_field (w : a.Point k p) :
    (recordContact W φ a.m p w.r w.h w.ht w.hp w.hd w.w).field = a.nativeField w := by
  let y := recordContact W φ a.m p w.r w.h w.ht w.hp w.hd w.w
  change y.field = arcPotential y.a y.b (-y.s)
  exact (funext y.arc_field).symm

theorem interior_entries [StandardBorelSpace Ω] [Nonempty Ω] :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ {p : Record.Point (scale k) a.q.L},
      ∀ w : a.Point k p, a.Active w →
      PointCut.Entry (supply P) (a.nativeField w) (-w.w.s) (scale k) C := by
  obtain ⟨_,_,_,hd⟩ := a.survey
  obtain ⟨C,hC,hh⟩ := PointCut.survey_entries hd
  refine ⟨C,hC,?_⟩
  filter_upwards [scale_tendsto.eventually hh] with k hk p w hw
  exact hk p.size.length p.size.length w.band hw.1 hw.2

end WaveRow
end Trajectory.Chart
end Critical
