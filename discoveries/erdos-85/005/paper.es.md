[English](paper.en.md) · [Lean](lean/BridgeEightZ.lean) · [SHA-256](verification.json)

# Al menos cinco eliminaciones adicionales para reparar un grafo de 81 vértices
Pascual · Mina π-onera · Nota 005 · Erdős 85 · 2026-12-30

Imaginemos una red de 81 puntos en la que cada punto tiene al menos nueve vecinos. No hay ningún circuito de cuatro puntos distintos, ni siquiera si se permiten diagonales. Retiramos un punto que tenía exactamente nueve vecinos. Desaparecen con él nueve enlaces. ¿Podemos recuperar las dos condiciones conservando casi intacta la red restante?

**Si existe una reparación, al menos cinco enlaces originales entre los 80 puntos restantes tienen que desaparecer.** Los nueve del punto retirado no cuentan. Podemos añadir enlaces en cualquier lugar. Comparamos el antes y el después, independientemente del orden de las operaciones.

## Enunciado y guía de la demostración
Sea G el grafo inicial, simple y no dirigido, v el punto retirado y F cualquier grafo simple no dirigido sobre los otros 80 puntos con grado mínimo al menos nueve y sin ciclos de longitud cuatro. El resultado afirma que al menos cinco aristas de G−v faltan en F.

La [nota 004](https://github.com/jpascualgb/Mina-pi-onera-results/blob/main/discoveries/erdos-85/004/paper.es.md) ya excluye menos de cuatro eliminaciones. Supongamos que hay exactamente cuatro. Sean S los nueve vecinos originales de v y T los otros 71 puntos. Llamamos doble a un punto que en F tiene exactamente dos vecinos en S. Incluimos los puntos de S en este recuento.

Dos puntos distintos no pueden tener dos vecinos comunes porque los cuatro formarían un ciclo prohibido. Además, bajo la hipótesis de cuatro eliminaciones, cada punto participa en como máximo una arista añadida y ninguna arista eliminada entre los 80 puntos toca S. Con estas restricciones, los lemas `matchingH06` y `splitH03` reducen el recuento a ocho o nueve dobles.

El bloque de cada centro de S está formado por sus vecinos en T en el grafo original G. Para contar dobles se evalúa la condición en F y se cuenta aparte el centro si también es doble.

- **Nueve dobles.** Tres centros distinguidos aportan como máximo dos, uno y cuatro dobles respectivamente, incluidos los propios centros cuando corresponde. El resto aporta a lo sumo uno en total. Solo hay sitio para ocho.
- **Ocho dobles, todos fuera de S.** El argumento de paridad usa los puntos de S que en F no tienen vecinos dentro de S y descarta este caso.
- **Ocho dobles, alguno en S.** Se identifica una arista eliminada entre dos dobles de T. Al menos ocho vecinos originales en T de uno de sus extremos tendrían que repartirse entre siete bloques distintos. Dos en un mismo bloque darían dos vecinos comunes en G a ese extremo y al centro del bloque.

Queda excluida la igualdad a cuatro. La prueba no establece que cinco basten, que existan G o F ni que se cumpla la monotonía eventual del problema 85.

## Antecedentes

La [formulación de Google DeepMind](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/85.lean) pregunta por el comportamiento del umbral para órdenes suficientemente grandes. Nuestra cota se refiere a una sola transición, de 81 a 80 vértices, y solo si existen los dos grafos descritos. La [nota 004](https://github.com/jpascualgb/Mina-pi-onera-results/blob/main/discoveries/erdos-85/004/paper.es.md) demostró que eran necesarias al menos cuatro eliminaciones adicionales con las mismas hipótesis. Aquí descartamos la igualdad a cuatro.

El [proyecto de Walters sobre extensión de grafos](https://github.com/rjwalters/lean-genius/issues/43623) estudia, entre otras vías, cómo añadir vértices. Su [resultado sobre reparación en grafos de polaridad binaria](https://github.com/rjwalters/lean-genius/commit/2d48a5307e) restringe las nuevas aristas a los vecinos del vértice retirado en una familia concreta. En nuestro enunciado se permiten adiciones entre cualesquiera supervivientes y se cuentan las aristas originales que faltan al final. Las hipótesis son diferentes. Esta comparación no demuestra prioridad científica.

## Comprobación y autoría

Pascual dirige Mina π-onera. La investigación, la formalización y la redacción contaron con asistencia de IA. La exposición anterior resume los casos. La prueba completa es [Mine.fiveDeletions](lean/BridgeEightZ.lean). La reconstrucción limpia de las 78 fuentes con Lean 4.35.0 produjo el mismo certificado que la ejecución original. Lo aceptaron leanchecker y leanchecker-paranoid, que comparten el núcleo de Lean. No afirmamos prioridad ni revisión humana externa.

Para reproducir el teorema desde la carpeta [lean](lean) en Bash con Lean 4.35.0 instalado, ejecuta

```bash
set -e
sha256sum -c SHA256SUMS
export LEAN_PATH="$PWD"
while IFS= read -r src || [[ -n "$src" ]]; do
  lean -o "${src%.lean}.olean" "$src"
done < orden.txt
```

[CheckfiveDeletions.lean](lean/CheckfiveDeletions.lean) · `propext`, `Classical.choice`, `Quot.sound`
