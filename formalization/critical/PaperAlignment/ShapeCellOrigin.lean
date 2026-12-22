import Critical.JointCellKernel
import Critical.JointCellFixed
import PaperAlignment.ShapePalette

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open TwoLoop.Return.FinitePart
open scoped FixedMass Topology
local instance segActiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1100000
open Critical.Shield.Method.PointCut

variable {γ H S A L B β C : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ χ : UnitTorusMollifier) {s : Seed.Setup β} (m : Method s)


theorem segment_active (hl : 0 ≤ L) (hb : 0 < B) (hγ : 0 < γ) (hh : 0 ≤ H) (ha : 0 ≤ A)
    (hs : 0 ≤ S) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {N ρ R z₀ : ℝ} (i : Cutoff) (r : Seed.Mesh s N (micro L B i))
      {j : ℕ}, j < r.k → 1 ≤ i.length → 0 < ρ → ρ ≤ 1 → ρ ≤ R → r.t j ≤ ρ^2 → 0 < z₀ → z₀ ≤ 1 →
      ∀ (F : Tape j → Test), Measurable (joint F) → Local F ρ H γ →
      Moments (supply P) (m.data W (segment φ χ t₀ ht₀) i r j) F ρ i.length S k →
      ∀ ψ : Test, (∀ x y, ‖ψ (x,y)‖ ≤ (A/R^2)*coarsePolynomialWeight R x) →
      Nonempty (PointCut.CellsAt (supply P) i.length (ρ/R) z₀ C k 0
        (Source.observed (supply P) (m.data W (segment φ χ t₀ ht₀) i r j) F ψ)) := by
  obtain ⟨D,hD,hm⟩ := weight_mass
  obtain ⟨K,hK,hlocal⟩ := active_local hγ hh ha
  have hsep := m.separation_pos (segment φ χ 0 ⟨le_rfl,zero_le_one⟩) L B
  let U := 2*m.separation (segment φ χ 0 ⟨le_rfl,zero_le_one⟩) L B
  have hU : 0 ≤ U := by unfold U; positivity
  let M := (8*(2*K+U)+3)^4
  obtain ⟨E₀,hE₀,hmom⟩ := normalized
  let C := 1 + D + M + E₀*A*S
  have h₀ : 0 ≤ M := by unfold M; positivity
  have hcost : 0 ≤ E₀*A*S := by positivity
  have hc : 1 ≤ C := by unfold C; linarith only [hD,h₀,
    hcost]
  refine ⟨C,hc,?_⟩
  intro t₀ ht₀ N ρ R z₀ i r j hj hi hρ hu hle ht hz hz' F hf hloc hm' ψ hψ
  have hr := hρ.trans_le hle
  have hq : 0 < ρ/R := div_pos hρ hr
  obtain ⟨n,hn,h₁,h₂⟩ := grid_number hρ hu
  have hd : 0 ≤ m.padding (segment φ χ t₀ ht₀) i r j :=
    (mul_nonneg i.positive.le (segment φ χ t₀ ht₀).radius_nonneg).trans (le_max_left _ _)
  obtain ⟨b,hb₁,hb₂⟩ := palette (q := ρ/R*z₀) hn hρ h₁ hK hU hd
    (margin_bound m i r hl hb hj hρ ht)
  let Y := m.data W (segment φ χ t₀ ht₀) i r j
  have hy : Measurable Y := m.data_measurable W (segment φ χ t₀ ht₀) i r j
  have hwt := (hm hn hρ hr hle h₁ h₂).trans
    (by unfold C; linarith only [h₀,hcost] : D ≤ C)
  have hc' : M ≤ C := by unfold C; linarith only [hD,hcost]
  have hc'' : E₀*A*S ≤ C := by unfold C; linarith only [hD,h₀]
  have hcount := hb₂.trans (mul_le_mul_of_nonneg_right hc' (by positivity))
  rw [Real.log_mul hq.ne' hz.ne',abs_of_nonpos (add_nonpos
    (Real.log_nonpos hq.le ((div_le_one hr).mpr hle)) (Real.log_nonpos hz.le hz'))] at hcount
  have hlog : 1 + -(Real.log (ρ/R)+Real.log z₀) = logMass (ρ/R) z₀ := by
    rw [logMass,abs_of_nonpos (Real.log_nonpos hq.le ((div_le_one hr).mpr hle)),
      abs_of_nonpos (Real.log_nonpos hz.le hz')]
    ring
  rw [hlog] at hcount
  have hp := hmom hn hρ hr hle h₂ ha hs hi hy hf hm' ψ hψ
  have hp' (u : Cubes n) (p : ℕ) :
      (∫ z, |cell ρ R F ψ u (Y z)|^p ∂(supply P)) ≤ scalar C i.length k p ^ p := by
    have hlog := Real.log_nonneg hi
    have hpos : 0 ≤ scalar (E₀*A*S) i.length k p := by unfold scalar; positivity
    exact (hp u p).2.trans (pow_le_pow_left₀ hpos (scalar_mono hi hc'' k p) p)
  exact active_grid W (segment φ χ t₀ ht₀) m i r hj hn (by unfold OffBall.reading; positivity : 0 < OffBall.reading K (ρ/R*z₀) ρ)
    hb₁ hq hc hcount (cellWeight R) (weight_small R) hwt (cell ρ R F ψ)
    (measurable_cell hf _ _ _) (fun u p => (hp u p).1) hp'
    (hlocal hn hρ hr hle h₂ hz hz' hloc ψ hψ) _
    (decompose hn hρ hr hy hf ψ (fun u => (hp u 1).1))

end Critical.Shield.Alarm.OffBall.Source
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance segAtFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Function
variable {H A γ K ρ R z : ℝ} {k : ℕ}


theorem segment_at_origin (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup)
    (hl : 0 ≤ L) (hb : 0 < B) (hh : 0 ≤ H) (hγ : 0 < γ) (ha : 0 ≤ A) (hk : 0 ≤ K) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.Origin W (segment φ χ t₀ ht₀) L B → 1 ≤ a.i.length →
      ∀ {ρ R : ℝ}, 0 < ρ → ρ ≤ R → R ≤ 1 → ∀ {s : ℝ} (hs : 0 < s), s = R^2/16 →
      ∀ {V : Space Ω → UnitTorusOperator}, (∀ f, Measurable (fun ω => V ω f)) →
      PointPrice (supply P) V ρ a.i.length A k →
      (ρ ≤ R/2 → ∃ j < a.r.k, a.r.t j ≤ ρ^2 ∧
        ∀ {t : ℝ} (ht : 0 < t), t = ρ^2/8 →
          HasTape W (segment φ χ t₀ ht₀) m a j ρ H γ (Source.raw ht ∘ V)) →
      ∀ {z : ℝ}, 0 < z → z ≤ 1 → ∀ v : UnitTorus, ‖v‖/R ≤ K*(1+|Real.log z|) →
        Nonempty (CellsAt (supply P) a.i.length (ρ/R) z C k 16
          (Point.linear (supply P) V hs R 0 v)) := by
  obtain ⟨D,hD,hd⟩ := residual_bound hk
  obtain ⟨C,hC,h⟩ := Source.segment_active W φ χ m hl hb hγ hh hD ha k
  let C' := C+4+64*A
  have hc : C ≤ C' := by unfold C'; linarith only [ha]
  refine ⟨C',hC.trans hc,?_⟩
  intro t₀ ht₀ a ho hn ρ R hρ hrR hu s hs hs' V hm hp htape z hz hz' v hv
  have hr := hρ.trans_le hrR
  by_cases hf : ρ ≤ R/2
  · obtain ⟨j,hj,hjt,ht⟩ := htape hf
    let t := ρ^2/8
    have ht' : 0 < t := by unfold t; positivity
    obtain ⟨F,hF,hlocal,he⟩ := ht ht' rfl
    have hvar := hp ht' (by unfold t; linarith only [sq_nonneg ρ])
      (by unfold t; linarith only [sq_nonneg ρ])
    have hhalf : t ≤ halfTime R := by
      unfold t halfTime
      linarith only [pow_le_pow_left₀ hρ.le hf 2]
    let ψ := residualTest hr t z v
    have hψ := hd hr hu ht' hhalf v hv
    have hobs := residual_observed (supply P) V hr ht' hhalf hs hs' v z
    rw [he] at hvar hobs
    have hc' : Nonempty (CellsAt (supply P) a.i.length (ρ/R) z C k 0
        (Source.observed (supply P) (m.data W (segment φ χ t₀ ht₀) a.i a.r j) F ψ)) := by
      obtain ⟨N,i,c,ξ,G,hG,hn',u,_,_,_,_,_,rfl⟩ := ho
      exact h ht₀ i u hj hn hρ (hrR.trans hu) hrR hjt hz hz' F hF hlocal hvar ψ hψ
    obtain ⟨w⟩ := hc'
    obtain ⟨w'⟩ := w.raise hn (div_pos hρ hr) (zero_le_one.trans hC) hc
    exact w'.transfer (.of_forall fun ω => (congrFun hobs ω).symm)
  · refine close_cell hρ hrR (by linarith only [hf]) hn ha
      (by unfold C'; linarith only [hC,ha]) (by unfold C'; linarith only [hC])
      hs hm (hp hs ?_ ?_) 0 v z
    · rw [hs']
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hρ.le hrR _) (by norm_num)
    · rw [hs']
      linarith only [pow_le_pow_left₀ hr.le (show R ≤ 2*ρ by linarith only [hf]) 2]

theorem segment_at_fixed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup)
    (hl : 0 ≤ L) (hb : 0 < B) (hh : 0 ≤ H) (hγ : 0 < γ) (ha : 0 ≤ A) (hk : 0 ≤ K) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.Origin W (segment φ χ t₀ ht₀) L B → 1 ≤ a.i.length →
      ∀ {ρ R : ℝ}, 0 < ρ → ρ ≤ R → R ≤ 1 → ∀ {s : ℝ} (hs : 0 < s), s = R^2/16 →
      ∀ {V : Space Ω → UnitTorusOperator}, (∀ f, Measurable (fun ω => V ω f)) →
      ∀ {t : ℝ} (ht : 0 < t), t ≤ ρ^2/16 →
      Source.Moments (supply P) id (Source.raw ht ∘ V) ρ a.i.length A k →
      (ρ ≤ R/2 → ∃ j < a.r.k, a.r.t j ≤ ρ^2 ∧
        HasTape W (segment φ χ t₀ ht₀) m a j ρ H γ (Source.raw ht ∘ V)) →
      ∀ {z : ℝ}, 0 < z → z ≤ 1 → ∀ v : UnitTorus, ‖v‖/R ≤ K*(1+|Real.log z|) →
        Nonempty (CellsAt (supply P) a.i.length (ρ/R) z C k 16
          (Point.linear (supply P) V hs R 0 v)) := by
  obtain ⟨D,hD,hd⟩ := residual_bound hk
  obtain ⟨C,hC,h⟩ := Source.segment_active W φ χ m hl hb hγ hh hD ha k
  let C' := C+4+64*(1+K)^16*A
  have hc : C ≤ C' := by unfold C'; exact le_add_of_le_of_nonneg (by linarith only) (by positivity)
  refine ⟨C',hC.trans hc,?_⟩
  intro t₀ ht₀ a ho hn ρ R hρ hrR hu s hs hs' V hm t ht' htt hvar htape z hz hz' v hv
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
        (Source.observed (supply P) (m.data W (segment φ χ t₀ ht₀) a.i a.r j) F ψ)) := by
      obtain ⟨N,i,c,ξ,G,hG,hn',u,_,_,_,_,_,rfl⟩ := ho
      exact h ht₀ i u hj hn hρ (hrR.trans hu) hrR hjt hz hz' F hF hlocal hvar ψ hψ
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
