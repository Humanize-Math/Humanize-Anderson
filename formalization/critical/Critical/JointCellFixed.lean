import Critical.JointCellEstimate
import Critical.JointCellResmooth

/-! Using the smoothing time of the left endpoint throughout an arc. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source

open Function
variable {H A γ K ρ R z : ℝ} {k : ℕ}

theorem at_fixed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (hl : 0 ≤ L) (hb : 0 < B) (hh : 0 ≤ H) (hγ : 0 < γ) (ha : 0 ≤ A) (hk : 0 ≤ K) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a : Course (Space Ω) m}, a.Origin W φ L B → 1 ≤ a.i.length →
      ∀ {ρ R : ℝ}, 0 < ρ → ρ ≤ R → R ≤ 1 → ∀ {s : ℝ} (hs : 0 < s), s = R^2/16 →
      ∀ {V : Space Ω → UnitTorusOperator}, (∀ f, Measurable (fun ω => V ω f)) →
      ∀ {t : ℝ} (ht : 0 < t), t ≤ ρ^2/16 →
      Source.Moments (supply P) id (Source.raw ht ∘ V) ρ a.i.length A k →
      (ρ ≤ R/2 → ∃ j < a.r.k, a.r.t j ≤ ρ^2 ∧
        HasTape W φ m a j ρ H γ (Source.raw ht ∘ V)) →
      ∀ {z : ℝ}, 0 < z → z ≤ 1 → ∀ v : UnitTorus, ‖v‖/R ≤ K*(1+|Real.log z|) →
        Nonempty (CellsAt (supply P) a.i.length (ρ/R) z C k 16
          (Point.linear (supply P) V hs R 0 v)) := by
  obtain ⟨D,hD,hd⟩ := residual_bound hk
  obtain ⟨C,hC,h⟩ := Source.active W φ m hl hb hγ hh hD ha k
  let C' := C+4+64*(1+K)^16*A
  have hc : C ≤ C' := by unfold C'; exact le_add_of_le_of_nonneg (by linarith only) (by positivity)
  refine ⟨C',hC.trans hc,?_⟩
  intro a ho hn ρ R hρ hrR hu s hs hs' V hm t ht' htt hvar htape z hz hz' v hv
  have hr := hρ.trans_le hrR
  by_cases hf : ρ ≤ R/2
  · obtain ⟨j,hj,hjt,ht⟩ := htape hf
    obtain ⟨F,hF,hlocal,he⟩ := ht
    have hhalf : t ≤ halfTime R := by
      unfold halfTime
      linarith only [htt,sq_nonneg ρ,pow_le_pow_left₀ hρ.le hf 2]
    let ψ := residualTest hr t z v
    have hψ := hd hr hu ht' hhalf v hv
    have hobs := residual_observed (supply P) V hr ht' hhalf hs hs' v z
    rw [he] at hvar hobs
    have hc' : Nonempty (CellsAt (supply P) a.i.length (ρ/R) z C k 0
        (Source.observed (supply P) (m.data W φ a.i a.r j) F ψ)) := by
      obtain ⟨N,i,c,ξ,G,hG,hn',u,_,_,_,_,_,rfl⟩ := ho
      exact h i u hj hn hρ (hrR.trans hu) hrR hjt hz hz' F hF hlocal hvar ψ hψ
    obtain ⟨w⟩ := hc'
    obtain ⟨w'⟩ := w.raise hn (div_pos hρ hr) (zero_le_one.trans hC) hc
    exact w'.transfer (.of_forall fun ω => (congrFun hobs ω).symm)
  · refine close_smooth hρ hrR (by linarith only [hf]) hn ha
      (by unfold C'; linarith only [hC, show 0 ≤ 64*(1+K)^16*A by positivity])
      (by unfold C'; linarith only [hC]) ht' hs ?_ hm hvar v z hv
    rw [hs']
    exact htt.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hρ.le hrR _) (by norm_num))

end PointCut
end Critical.Shield.Method
