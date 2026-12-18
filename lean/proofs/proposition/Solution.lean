import Target

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have h4 := h 4 (by decide)
  dsimp only at h4
  let first : Fin 4 := ⟨0, by decide⟩
  let last : Fin 4 := ⟨3, by decide⟩
  let spectra : Set (Fin 4 → ℂ) :=
    {x | x first = 1 ∧
      ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
        (∀ i j, 0 ≤ A i j) ∧
        (∀ i, Finset.univ.sum (fun j : Fin 4 => A i j) = 1) ∧
        Matrix.charpoly (Matrix.of (fun i j : Fin 4 => (A i j : ℂ))) =
          Finset.univ.prod (fun i : Fin 4 => Polynomial.X - Polynomial.C (x i))}
  let x : Fin 4 → ℂ := fun i => if i = first then 1 else 0
  have hx : x ∈ spectra := by
    refine ⟨by simp [x], fun _ j => if j = last then (1 : ℝ) else 0, ?_, ?_, ?_⟩
    · intro _ j
      by_cases hj : j = last <;> simp [hj]
    · intro _
      simp [last]
    · let M : Matrix (Fin 4) (Fin 4) ℂ :=
        Matrix.of (fun _ j : Fin 4 => ((if j = last then (1 : ℝ) else 0 : ℝ) : ℂ))
      have htri : M.charmatrix.BlockTriangular id := by
        intro i j hij
        have hne : i ≠ j := ne_of_gt hij
        have hj : j ≠ last := by
          intro heq
          subst heq
          have hi : i.val < 4 := i.isLt
          have hlt : 3 < i.val := hij
          omega
        simp [Matrix.charmatrix, M, hne, hj]
      have hcp : M.charpoly = Finset.univ.prod (fun i : Fin 4 => M.charmatrix i i) :=
        Matrix.det_of_isUpperTriangular htri
      rw [hcp]
      simp [Matrix.charmatrix, M, x, first, last, Fin.prod_univ_four]
      ring
  have hx_not_int : x ∉ interior spectra := by
    intro hint
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint) with ⟨ε, hε, hball⟩
    let y : Fin 4 → ℂ := fun i => if i = first then 1 + ((ε / 2 : ℝ) : ℂ) else 0
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      by_cases hi : i = first
      · subst hi
        simp only [y, x, ↓reduceIte, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (half_pos hε)]
        linarith
      · simp [y, x, hi, hε]
    have hy_spec : y ∈ spectra := hball hy_ball
    have hy0 : y first = 1 := hy_spec.1
    simp only [y, ↓reduceIte] at hy0
    have hre := congrArg Complex.re hy0
    simp at hre
    linarith
  have hx_front : x ∈ frontier spectra := ⟨subset_closure hx, hx_not_int⟩
  have hnot := (h4 x hx_front).2 2 (by norm_num)
  have hfixed : (fun i : Fin 4 => if i = first then (1 : ℂ) else ((2 : ℝ) : ℂ) * x i) = x := by
    funext i
    by_cases hi : i = first <;> simp [x, hi]
  rw [hfixed] at hnot
  exact hnot hx
